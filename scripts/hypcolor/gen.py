"""Generate the kernel-checked certificate of a semi-hyperbolic color code.

    python3 scripts/hypcolor/gen.py SPEC L NAME OUTDIR c1,c2 "doc line"

SPEC and L are a tiling spec and a side length as in tools/hypdist/codes.txt,
NAME is the Lean namespace, OUTDIR the directory of the instance, and c1,c2
the two colors whose restrictions are searched. The construction of the tiling
is imported from tools/hypdist (HYPDIST environment variable; default: the
untracked directory of the main checkout). Nothing computed here is trusted:
every table written is re-checked by the kernel. The asserts and `simulate`
mirror the Lean checks so that a bad certificate is caught here rather than
by a slow build.

Files written to OUTDIR:

  Data.lean          triangulation, symmetry, rank certificate, witnesses
  Color<c>Data.lean  the certificate of the color c
  Check<k>.lean      the kernel checks, cut into ranges and packed into files
                     of bounded estimated running time
  Code.lean          the assembly: validity, k, the distance

The kernel keeps every intermediate term of one `decide +kernel`, so tables
are emitted as small blocks behind a tree of definitions, signatures as lists
of set bits, and every long check as several theorems.
"""
import heapq
import itertools
import os
import sys
from collections import deque

HYPDIST = os.environ.get("HYPDIST", "/Users/stavanjain/Code/QECLean/tools/hypdist")
sys.path.insert(0, HYPDIST)
from hyp import Code  # noqa: E402
from tilings import tiling  # noqa: E402
from witness import string_logical, left_action, syndrome_zero  # noqa: E402

LEAF_BITS = 65536
# estimated kernel seconds per item of each check, and per theorem (measured;
# a table lookup costs about 40 microseconds, decoding an adjacency list a few
# milliseconds, which dominates the edge and square checks: 5 to 15 ms each)
RATE = dict(tables=0.0040, sym=0.0040, dart=0.0010, edge=0.010, vertex=0.0010, square=0.012,
            colorsym=0.0020, star=0.0025, rank=0.0025, step=0.0009, node=0.0015, closed=0.012, cut=0.05)
THEOREM_SECONDS = 0.7
# The kernel retains every intermediate term of one theorem: measured megabytes
# per item. A range is cut so that one theorem stays below SEG_MB.
MEM = dict(tables=1.0, sym=0.8, dart=0.3, edge=1.2, vertex=0.3, star=0.6, square=1.0, colorsym=0.6,
           rank=0.3, step=0.18)
SEG_MB = float(os.environ.get("HYPCOLOR_SEG_MB", "450"))
SEG_SECONDS = float(os.environ.get("HYPCOLOR_SEG", "40"))
FILE_SECONDS = float(os.environ.get("HYPCOLOR_FILE", "90"))
# A search is cut into subtrees of at most this many nodes, a closed walk
# counting for 8: the kernel keeps about 0.2 MB per unit until the theorem ends.
SEARCH_CAP = int(os.environ.get("HYPCOLOR_SEARCH", "5000"))
# In the regime of two cycles (`lim >= sys + 5`) the nested cuts grow large:
# their cost is counted by the vertices they walk around, this many for the
# time and memory of one cut of the other regime.
CUT_UNIT = 25
# estimated kernel seconds for one ball of the shrunk lattice (`okShort`)
BALL_SECONDS = 0.6


def weight(nodes, closed, cuts):
    """The size of a part of a search, in units of one node."""
    return nodes + 8 * closed + 40 * cuts


def search_seconds(nodes, closed, cuts):
    return nodes * RATE["node"] + closed * RATE["closed"] + cuts * RATE["cut"]


def bits(m):
    return max(1, int(m).bit_length())


def pack(values, width):
    x = 0
    for i, v in enumerate(values):
        assert 0 <= v < (1 << width), (v, width)
        x |= v << (width * i)
    return x


def search_stmt(fn, q0, path, branches, end):
    """The statement `fn tables q0 [path] [branches] = true`, indented, on
    several lines when the path is long."""
    lists = "[%s]" % ", ".join(map(str, path))
    if branches is not None:
        lists += " [%s]" % ", ".join(map(str, branches))
    one = "    %s tables %d %s%s" % (fn, q0, lists, end)
    if len(one) <= 100:
        return one
    lines = ["    %s tables %d" % (fn, q0), "      [%s]" % ", ".join(map(str, path))]
    assert len(lines[1]) <= 100
    last = ("[%s]" % ", ".join(map(str, branches)) if branches is not None else "") + end
    if branches is None and len(lines[1]) + len(end) <= 100:
        lines[1] += end
    else:
        lines.append("      " + last.strip())
    return "\n".join(lines)


def join_term(leaves):
    """The Lean term joining consecutive ranges, as a balanced tree of
    `seg_join`: a chain nested a few hundred deep exceeds the elaborator's
    recursion depth."""
    def tree(lo, hi, ind):
        if hi - lo == 1:
            return "(%s)" % leaves[lo]
        mid = (lo + hi + 1) // 2
        return "(seg_join\n%s%s\n%s%s)" % (ind, tree(lo, mid, ind + "  "), ind, tree(mid, hi, ind + "  "))
    return "forall_lt_of_seg\n    " + tree(0, len(leaves), "      ")


class Gen:
    def __init__(self, spec, L, name):
        self.spec, self.L, self.name = spec, L, name
        self.code = code = Code(tiling(spec), L)
        self.n, self.nv, self.per = code.n, code.nv, code.per
        # a search node updates a mask with one bit per vertex: measured
        # 1.4 ms per node at 3.5k vertices, 3.5 ms at 47k
        RATE["node"] = 0.0010 + 5.5e-8 * code.nv
        self.out = []
        self.tabs = {}
        self.checks = []   # (theorem text, estimated seconds, colors used)
        self.segs = {}     # key -> list of (theorem name, lo, hi)
        self.sclass = {}   # color -> class of each base dart
        self.wide = {}     # color -> whether the search runs beyond sys + 2
        self.rest = {}     # color -> whether a second cycle is possible (beyond sys + 4)
        self.asm = {}      # color -> the theorems assembling the split searches
        self.need = {}     # color -> the base darts that are searched from

    # ---------------------------------------------------------- Lean output
    def emit(self, s=""):
        for line in s.split("\n"):
            self.out.append(line.rstrip())

    def table(self, name, values, width=None):
        """A table as a function from block index to a block of entries."""
        width = width or bits(max(values) if values else 0)
        m = max(1, LEAF_BITS // width)
        self.tabs[name] = (width, m)
        blocks = [values[i:i + m] for i in range(0, max(1, len(values)), m)]
        for j, blk in enumerate(blocks):
            x = pack(blk, width)
            chunks = []
            while x:
                chunks.append(x & ((1 << 256) - 1))
                x >>= 256
            self.emit("/-- Block %d of the table `%s` (%d-bit entries). -/" % (j, name, width))
            if not chunks:
                self.emit("def %s_L%d : ℕ := 0" % (name, j))
            else:
                self.emit("def %s_L%d : ℕ := packChunks [" % (name, j))
                for i, ch in enumerate(chunks):
                    self.emit("    0x%x%s" % (ch, "," if i + 1 < len(chunks) else ""))
                self.emit("  ]")
            self.emit()
        counter = [0]

        def build(lo, hi, top=False):
            if hi - lo == 1:
                if top:
                    self.emit("/-- The blocks of the table `%s`. -/" % name)
                    self.emit("def %s (_ : ℕ) : ℕ := %s_L%d" % (name, name, lo))
                    self.emit()
                return "%s_L%d" % (name, lo)
            mid = (lo + hi) // 2
            left, right = build(lo, mid), build(mid, hi)
            if top:
                nm = name
                self.emit("/-- The blocks of the table `%s`. -/" % name)
            else:
                nm = "%s_N%d" % (name, counter[0])
                counter[0] += 1
                self.emit("/-- Blocks %d to %d of the table `%s`. -/" % (lo, hi - 1, name))
            head = "def %s (k : ℕ) : ℕ :=" % nm
            body = "bif Nat.blt k %d then %s else %s" % (mid, left, right)
            # 14 more characters for the `noncomputable ` that `write` adds
            sep = " " if len(head) + len(body) + 15 <= 100 else "\n  "
            self.emit(head + sep + body)
            self.emit()
            return nm + " k"
        build(0, len(blocks), top=True)
        return width

    def look(self, name, index, indent="    "):
        width, m = self.tabs[name]
        mask = str((1 << width) - 1) if width <= 32 else "(Nat.sub (Nat.pow 2 %d) 1)" % width
        return ("\n%sNat.land (Nat.shiftRight (%s (Nat.div (%s) %d))\n%s  (Nat.mul %d (Nat.mod (%s) %d)))\n%s  %s"
                % (indent, name, index, m, indent, width, index, m, indent, mask))

    def header(self, title, doc, imports):
        self.out = []
        self.emit("module")
        self.emit()
        for imp in imports:
            self.emit("public import " + imp)
        self.emit()
        self.emit("/-!")
        self.emit("# " + title)
        self.emit()
        self.emit("Generated by `scripts/hypcolor/gen.py`; do not edit. " + doc)
        self.emit("-/")
        self.emit()
        self.emit("@[expose] public section")
        self.emit()
        self.emit("namespace Quantum.Stabilizer.HyperbolicColor.%s" % self.name)
        self.emit()
        self.emit("open ColorSurface")
        self.emit()

    def write(self, outdir, fname):
        self.emit("end Quantum.Stabilizer.HyperbolicColor.%s" % self.name)
        # the tables are only ever reduced by the kernel: not compiling them
        # keeps the build products small
        self.out = ["noncomputable " + x if x.startswith("def ") else x for x in self.out]
        with open(os.path.join(outdir, fname), "w") as f:
            f.write("\n".join(self.out) + "\n")
        size = sum(len(x) + 1 for x in self.out)
        self.out = []
        return size

    def segmented(self, key, total, kind, stmt, colors=()):
        """Cut the check `stmt % (lo, hi)` over [0, total) into ranges."""
        rate = RATE[kind]
        size = max(1, min(int(SEG_SECONDS / rate), int(SEG_MB / MEM[kind])))
        names = []
        lo = 0
        while lo < total or not names:
            hi = min(total, lo + size)
            nm = "%s_seg_%d" % (key, len(names))
            self.checks.append(("theorem %s :\n    %s = true := by\n  decide +kernel" % (nm, stmt % (lo, hi)),
                                (hi - lo) * rate + THEOREM_SECONDS, set(colors)))
            names.append((nm, lo, hi))
            lo = hi
            if total == 0:
                break
        self.segs[key] = names

    def joined(self, key, ok):
        """The Lean term proving the condition on [0, total) from the ranges."""
        return join_term(["%s %s" % (ok, nm) for nm, _, _ in self.segs[key]])

    # ------------------------------------------- triangulation and symmetry
    def base(self):
        code, n, nv = self.code, self.n, self.nv
        wq, wv = bits(n - 1), bits(nv - 1)
        self.wq, self.wv = wq, wv
        self.table("nbTab", [code.nb[q][c] for q in range(n) for c in range(3)], wq)
        self.table("vtxTab", [code.tri[q][c] for q in range(n) for c in range(3)], wv)
        self.table("colTab", code.vcol, 2)
        rep = [None] * nv
        self.star = [[] for _ in range(nv)]
        for q in range(n):
            for c in range(3):
                self.star[code.tri[q][c]].append(q)
                if rep[code.tri[q][c]] is None:
                    rep[code.tri[q][c]] = q
        self.rep = rep
        lrank = [[0] * 3 for _ in range(n)]
        for f in range(nv):
            c = code.vcol[f]
            dist = {rep[f]: 0}
            dq = deque([rep[f]])
            while dq:
                q = dq.popleft()
                for a in range(3):
                    if a != c and code.nb[q][a] not in dist:
                        dist[code.nb[q][a]] = dist[q] + 1
                        dq.append(code.nb[q][a])
            assert len(dist) == len(self.star[f])
            for q, d in dist.items():
                lrank[q][c] = d
        self.table("lrankTab", [lrank[q][c] for q in range(n) for c in range(3)])
        self.table("lrepTab", rep, wq)
        self.emit("/-- The triangulation. -/")
        self.emit("def tables : Tables where")
        self.emit("  n := %d" % n)
        self.emit("  nv := %d" % nv)
        self.emit("  nb := fun c q => " + self.look("nbTab", "Nat.add (Nat.mul 3 q) c"))
        self.emit("  vtx := fun c q => " + self.look("vtxTab", "Nat.add (Nat.mul 3 q) c"))
        self.emit("  col := fun f => " + self.look("colTab", "f"))
        self.emit("  lrep := fun f => " + self.look("lrepTab", "f"))
        self.emit("  lrank := fun c q => " + self.look("lrankTab", "Nat.add (Nat.mul 3 q) c"))
        self.emit()
        self.segmented("tables", n, "tables", "tables.checkIn %d %d")

    def sym(self):
        code, n, per = self.code, self.n, self.per
        tab = code.tab
        N = len(tab)
        auts = []
        for x in range(3):
            img = {0: tab[0][x]}
            dq = deque([0])
            while dq:
                g = dq.popleft()
                for y in range(3):
                    if tab[g][y] not in img:
                        img[tab[g][y]] = tab[img[g]][y]
                        dq.append(tab[g][y])
            auts.append([img[g] for g in range(N)])
        wl = [None] * N
        wl[0] = 0
        dq = deque([0])
        while dq:
            g = dq.popleft()
            for y in range(3):
                if wl[tab[g][y]] is None:
                    wl[tab[g][y]] = wl[g] + 1
                    dq.append(tab[g][y])
        aut = [[auts[x][q // per] * per + q % per for q in range(n)] for x in range(3)]
        arank = [wl[q // per] for q in range(n)]
        for q in range(n):
            assert q < per or any(arank[aut[x][q]] < arank[q] for x in range(3))
            for x in range(3):
                assert aut[x][aut[x][q]] == q
                for c in range(3):
                    assert aut[x][code.nb[q][c]] == code.nb[aut[x][q]][c]
        self.table("autTab", [aut[x][q] for q in range(n) for x in range(3)], self.wq)
        self.table("arankTab", arank)
        self.emit("/-- Three automorphisms and the orbit certificate. -/")
        self.emit("def sym : SymTables where")
        self.emit("  aut := fun g q => " + self.look("autTab", "Nat.add (Nat.mul 3 q) g"))
        self.emit("  per := %d" % per)
        self.emit("  arank := fun q => " + self.look("arankTab", "q"))
        self.emit()
        self.segmented("sym", n, "sym", "sym.checkIn tables %d %d")

    # ------------------------------------------------- symmetry of the colors
    def colorsym(self, c):
        """A symmetry of the triangulation that moves the color `c`, if any:
        a bijection of the triangles carrying the neighbor across the side of
        color `x` to the neighbor across the side of color `pi[x]`."""
        code, n, per, nb = self.code, self.n, self.per, self.code.nb
        for pi in itertools.permutations(range(3)):
            if pi[c] == c:
                continue
            for t in range(per):
                phi = [None] * n
                phi[0] = t
                dq, good, cnt = deque([0]), True, 1
                while dq and good:
                    q = dq.popleft()
                    for x in range(3):
                        r, img = nb[q][x], nb[phi[q]][pi[x]]
                        if phi[r] is None:
                            phi[r] = img
                            cnt += 1
                            dq.append(r)
                        elif phi[r] != img:
                            good = False
                            break
                if good and cnt == n and len(set(phi)) == n:
                    inv = [0] * n
                    for q in range(n):
                        inv[phi[q]] = q
                    pinv = [pi.index(x) for x in range(3)]
                    self.table("csMapTab", phi, self.wq)
                    self.table("csInvTab", inv, self.wq)
                    self.table("csPermTab", list(pi), 2)
                    self.table("csPinvTab", pinv, 2)
                    self.emit("/-- A symmetry of the triangulation that permutes the colors by")
                    self.emit("`%s`. -/" % " ".join("%d ↦ %d" % (x, pi[x]) for x in range(3)))
                    self.emit("def colorsym : ColorSymTables where")
                    self.emit("  map := fun q => " + self.look("csMapTab", "q"))
                    self.emit("  inv := fun q => " + self.look("csInvTab", "q"))
                    self.emit("  perm := fun x => " + self.look("csPermTab", "x"))
                    self.emit("  pinv := fun x => " + self.look("csPinvTab", "x"))
                    self.emit()
                    self.segmented("colorsym", n, "colorsym", "colorsym.checkIn tables %d %d")
                    return pi
        return None

    # ------------------------------------------------------ rank certificate
    def rank(self):
        """A peeling order on the vertices: all but two are numbered, each with
        a triangle whose other two vertices are unnumbered or numbered earlier."""
        code, n, nv = self.code, self.n, self.nv
        z1, z2 = code.tri[0][0], code.tri[0][1]
        pos, piv, inv = [0] * nv, [0] * nv, [0] * nv
        done = [False] * nv
        cnt = [0] * n
        nxt = 1
        todo = deque()

        def resolve(f):
            done[f] = True
            for q in self.star[f]:
                cnt[q] += 1
                if cnt[q] == 2:
                    todo.append(q)
        resolve(z1)
        resolve(z2)
        while todo:
            q = todo.popleft()
            for c in range(3):
                f = code.tri[q][c]
                if not done[f]:
                    pos[f], piv[f], inv[nxt] = nxt, q, f
                    nxt += 1
                    resolve(f)
        assert all(done), "surface not connected"
        for f in range(nv):
            if pos[f]:
                q = piv[f]
                assert code.tri[q][code.vcol[f]] == f and inv[pos[f]] == f
                assert all(pos[code.tri[q][c]] < pos[f] for c in range(3) if c != code.vcol[f])
            else:
                assert f in (z1, z2)
        self.k = n - 2 * (nv - 2)
        assert self.k == 2 * code.b1, (self.k, code.b1)
        self.table("rposTab", pos, bits(nv))
        self.table("rpivTab", piv, self.wq)
        self.table("rinvTab", inv, self.wv)
        self.emit("/-- A peeling order on the vertices: the rank certificate. -/")
        self.emit("def rank : RankTables where")
        self.emit("  pos := fun f => " + self.look("rposTab", "f"))
        self.emit("  piv := fun f => " + self.look("rpivTab", "f"))
        self.emit("  inv := fun i => " + self.look("rinvTab", "i"))
        self.emit("  z1 := %d" % z1)
        self.emit("  z2 := %d" % z2)
        self.emit()
        self.segmented("rank", nv, "rank", "rank.checkIn tables %d %d")

    # ------------------------------------------------------------ one color
    def color(self, c, lim, sys_):
        code, n, nv, per = self.code, self.n, self.nv, self.per
        a, b = [x for x in range(3) if x != c]
        darts = [q for q in range(n) if q < code.nb[q][c]]
        key = lambda q: (code.tri[q][a], code.tri[q][b])
        darts.sort(key=key)
        ne = len(darts)
        assert all(key(darts[i]) < key(darts[i + 1]) for i in range(ne - 1)), "parallel edges"
        num = [0] * n
        for e, q in enumerate(darts):
            num[q] = e
            num[code.nb[q][c]] = e
        left = [code.tri[q][a] for q in darts]
        right = [code.tri[q][b] for q in darts]
        fL = [code.tri[q][c] for q in darts]
        fR = [code.tri[code.nb[q][c]][c] for q in darts]
        adj = [[] for _ in range(nv)]
        for e in range(ne):
            adj[left[e]].append((e, right[e]))
            adj[right[e]].append((e, left[e]))
        dmax = max(len(x) for x in adj)
        base_s = [left[num[q0]] for q0 in range(per)]
        # tree: breadth first from the base
        up, depth, seen = [0] * nv, [0] * nv, [False] * nv
        kind, wit = [None] * ne, [0] * ne
        for r in base_s + list(range(nv)):
            if seen[r] or not adj[r]:
                continue
            seen[r] = True
            dq = deque([r])
            while dq:
                u = dq.popleft()
                for e, v in adj[u]:
                    if not seen[v]:
                        seen[v] = True
                        up[v], depth[v] = e + 1, depth[u] + 1
                        kind[e], wit[e] = 1, v
                        dq.append(v)
        # cotree: rooted far from the base, so that the edges near the base
        # lie on few fundamental cycles (their signatures have few bits)
        fadj = [[] for _ in range(nv)]
        fall = [[] for _ in range(nv)]
        for e in range(ne):
            if fL[e] != fR[e]:
                fall[fL[e]].append(fR[e])
                fall[fR[e]].append(fL[e])
                if kind[e] is None:
                    fadj[fL[e]].append((e, fR[e]))
                    fadj[fR[e]].append((e, fL[e]))
        far = {}
        dq = deque()
        for q0 in range(per):
            f = code.tri[q0][c]
            if f not in far:
                far[f] = 0
                dq.append(f)
        last = None
        while dq:
            f = dq.popleft()
            last = f
            for g in fall[f]:
                if g not in far:
                    far[g] = far[f] + 1
                    dq.append(g)
        par, pos, fseen, order = [0] * nv, [0] * nv, [False] * nv, []
        for r in [last] + list(range(nv)):
            if fseen[r] or code.vcol[r] != c:
                continue
            fseen[r] = True
            dq = deque([r])
            while dq:
                f = dq.popleft()
                for e, g in fadj[f]:
                    if not fseen[g]:
                        fseen[g] = True
                        par[g], pos[g] = e + 1, pos[f] + 1
                        kind[e], wit[e] = 0, g
                        order.append(g)
                        dq.append(g)
        sig, lo = [0] * ne, []
        for e in range(ne):
            if kind[e] is None:
                kind[e], wit[e] = 2, len(lo)
                sig[e] = 1 << len(lo)
                lo.append(e)
        w = max(1, len(lo))
        fedges = [[] for _ in range(nv)]
        for e in range(ne):
            if fL[e] != fR[e]:
                fedges[fL[e]].append(e)
                fedges[fR[e]].append(e)
        for f in reversed(order):
            e0 = par[f] - 1
            s = 0
            for e in fedges[f]:
                if e != e0:
                    s ^= sig[e]
            sig[e0] = s
        # the walk around each vertex of color c: mirror of `StarOK`
        deg = [0] * nv
        for f in range(nv):
            if code.vcol[f] != c:
                continue
            deg[f] = len(self.star[f])
            r = self.rep[f]
            assert code.tri[r][c] == f and deg[f] > 0 and deg[f] % 2 == 0
            lst, q, x, y = [], r, a, b
            for _ in range(deg[f]):
                lst.append(q)
                q = code.nb[q][x]
                x, y = y, x
            assert q == r and len(set(lst)) == len(lst), "walk around a vertex"
            s = 0
            for q in lst:
                s ^= sig[num[q]]
            assert s == 0, "signature is not a cocycle"
        # potentials. The reference signatures follow a shortest-path tree from
        # the start vertex inside a ball and are zero outside it: any labels
        # give valid potentials, and a closed walk of length at most `lim`
        # stays within distance lim/2 of its start.
        cap = lim + 2
        rpre = lim // 2 + 3
        ball, bidx = [], [0] * nv
        d0s, d1s, pres = [], [], []
        # Symmetry breaking: the type of a triangle is its number modulo `per`
        # (the automorphisms preserve it), the type of an edge the smaller
        # type of its two darts. A cycle is moved so that a dart of least type
        # lies in the base, so the search from the base dart `q0` only crosses
        # edges of type at least `q0`, and is not needed at all when the other
        # dart of its edge has a smaller type.
        etab = [min(q % per, code.nb[q][c] % per) for q in darts]
        need = [q0 for q0 in range(per) if q0 <= code.nb[q0][c] % per]
        sclass = [need.index(q0) if q0 in need else 0 for q0 in range(per)]
        ns = len(need)
        for t0 in need:
            s = left[num[t0]]
            d0, pre = [None] * nv, [0] * nv
            d0[s] = 0
            dq = deque([s])
            full = {s: 0}
            while dq:
                u = dq.popleft()
                for e, v in adj[u]:
                    if etab[e] >= t0 and d0[v] is None:
                        d0[v] = d0[u] + 1
                        full[v] = full[u] ^ sig[e]
                        if d0[v] <= rpre:
                            pre[v] = full[v]
                            if not bidx[v]:
                                ball.append(v)
                                bidx[v] = len(ball)
                        dq.append(v)
            INF = 10 ** 9
            d1 = [INF] * nv
            heap = []
            for e in range(ne):
                u, v = left[e], right[e]
                if etab[e] < t0 or d0[u] is None:
                    continue
                if pre[u] ^ sig[e] != pre[v]:
                    for x, y in ((u, v), (v, u)):
                        if d0[y] + 1 < d1[x]:
                            d1[x] = d0[y] + 1
                            heapq.heappush(heap, (d1[x], x))
            while heap:
                d, u = heapq.heappop(heap)
                if d > d1[u]:
                    continue
                for e, v in adj[u]:
                    if etab[e] >= t0 and pre[u] ^ sig[e] == pre[v] and d + 1 < d1[v]:
                        d1[v] = d + 1
                        heapq.heappush(heap, (d + 1, v))
            d0s.append([cap if x is None else min(x, cap) for x in d0])
            d1s.append([min(x, cap) for x in d1])
            pres.append(pre)
        K = dict(c=c, a=a, b=b, ne=ne, num=num, dart=darts, sig=sig, w=w, adj=adj, lim=lim,
                 sys=sys_, d0=d0s, d1=d1s, pre=pres, left=left, right=right, fL=fL, fR=fR,
                 dmax=dmax, sclass=sclass, etab=etab, need=need)
        stats = self.simulate(K)
        # ---- Lean
        t = "c%d" % c
        we = bits(ne - 1)
        self.table(t + "numTab", num, we)
        self.table(t + "dartTab", darts, self.wq)
        offs, idxs = [0], []
        for e in range(ne):
            x, i = sig[e], 0
            while x:
                if x & 1:
                    idxs.append(i)
                x >>= 1
                i += 1
            offs.append(len(idxs))
        self.table(t + "sigOff", offs)
        self.table(t + "sigIdx", idxs if idxs else [0], bits(w))
        self.table(t + "degTab", deg)
        self.table(t + "parTab", par)
        self.table(t + "posTab", pos)
        self.table(t + "upTab", up)
        self.table(t + "depthTab", depth)
        self.table(t + "kindTab", kind, 2)
        self.table(t + "witTab", wit)
        self.table(t + "loTab", lo if lo else [0], we)
        rec = 1 + we + self.wv
        rows = []
        for v in range(nv):
            x = 0
            for i, (e, u) in enumerate(adj[v]):
                x |= (1 | (e << 1) | (u << (1 + we))) << (rec * i)
            rows.append(x)
        self.table(t + "adjTab", rows, dmax * rec)
        wd = bits(cap)
        self.table(t + "d0Tab", [x for row in d0s for x in row], wd)
        self.table(t + "d1Tab", [x for row in d1s for x in row], wd)
        nb_ = len(ball)
        poffs, pidxs = [0], []
        for j in range(ns):
            for v in ball:
                x, i = pres[j][v], 0
                while x:
                    if x & 1:
                        pidxs.append(i)
                    x >>= 1
                    i += 1
                poffs.append(len(pidxs))
        assert all(pres[j][v] == 0 for j in range(ns) for v in range(nv) if not bidx[v])
        self.table(t + "sclassTab", sclass)
        self.table(t + "etabTab", etab)
        self.table(t + "ballTab", bidx)
        self.table(t + "preOff", poffs)
        self.table(t + "preIdx", pidxs if pidxs else [0], bits(w))
        self.emit("/-- The signature of an edge: the OR of its listed bits. -/")
        self.emit("def %ssig (e : ℕ) : ℕ :=" % t)
        self.emit("  sparseOr (fun p => %s)" % self.look(t + "sigIdx", "p", "      "))
        self.emit("    (Nat.sub (%s)" % self.look(t + "sigOff", "Nat.succ e", "      "))
        self.emit("      (%s))" % self.look(t + "sigOff", "e", "        "))
        self.emit("    (%s) 0" % self.look(t + "sigOff", "e", "      "))
        self.emit()
        self.emit("/-- The reference signature of a vertex for the search from a base dart:")
        self.emit("stored for the vertices near the base only, zero elsewhere. -/")
        self.emit("def %spre (j v : ℕ) : ℕ :=" % t)
        self.emit("  bif Nat.beq (%s) 0 then 0" % self.look(t + "ballTab", "v", "      "))
        pix = "Nat.add (Nat.mul %d j) (Nat.pred (%s))" % (nb_, self.look(t + "ballTab", "v", "          "))
        self.emit("  else sparseOr (fun p => %s)" % self.look(t + "preIdx", "p", "      "))
        self.emit("    (Nat.sub (%s)" % self.look(t + "preOff", "Nat.succ (%s)" % pix, "      "))
        self.emit("      (%s))" % self.look(t + "preOff", pix, "        "))
        self.emit("    (%s) 0" % self.look(t + "preOff", pix, "      "))
        self.emit()
        self.emit("/-- The certificate for the color %d. -/" % c)
        self.emit("def color%d : ColorTables where" % c)
        self.emit("  c := %d" % c)
        self.emit("  a := %d" % a)
        self.emit("  b := %d" % b)
        self.emit("  ne := %d" % ne)
        self.emit("  num := fun q => " + self.look(t + "numTab", "q"))
        self.emit("  dart := fun e => " + self.look(t + "dartTab", "e"))
        self.emit("  sig := %ssig" % t)
        self.emit("  deg := fun f => " + self.look(t + "degTab", "f"))
        self.emit("  par := fun f => " + self.look(t + "parTab", "f"))
        self.emit("  pos := fun f => " + self.look(t + "posTab", "f"))
        self.emit("  up := fun v => " + self.look(t + "upTab", "v"))
        self.emit("  depth := fun v => " + self.look(t + "depthTab", "v"))
        self.emit("  kind := fun e => " + self.look(t + "kindTab", "e"))
        self.emit("  wit := fun e => " + self.look(t + "witTab", "e"))
        self.emit("  loEdge := fun i => " + self.look(t + "loTab", "i"))
        self.emit("  adj := fun v => unpackAdjGo %d %d %d (%s)" % (we, self.wv, dmax, self.look(t + "adjTab", "v")))
        self.emit("  lim := %d" % lim)
        self.emit("  sys := %d" % sys_)
        self.emit("  per := %d" % per)
        self.emit("  etab := fun e => " + self.look(t + "etabTab", "e"))
        idx = "Nat.add (Nat.mul %d j) v" % nv
        self.emit("  sclass := fun q0 => " + self.look(t + "sclassTab", "q0"))
        self.emit("  d0 := fun j v => " + self.look(t + "d0Tab", idx))
        self.emit("  d1 := fun j v => " + self.look(t + "d1Tab", idx))
        self.emit("  pre := %spre" % t)
        self.emit()
        cs = (c,)
        self.segmented("color%d_edge" % c, ne, "edge", "color%d.edgeIn tables %%d %%d" % c, cs)
        self.segmented("color%d_dart" % c, n, "dart", "color%d.dartIn tables %%d %%d" % c, cs)
        self.segmented("color%d_vertex" % c, nv, "vertex", "color%d.vertexIn tables %%d %%d" % c, cs)
        self.segmented("color%d_star" % c, nv, "star", "color%d.starIn tables %%d %%d" % c, cs)
        self.wide[c] = lim >= sys_ + 3
        self.rest[c] = lim >= sys_ + 5
        R = "Rest" if self.rest[c] else ""
        if self.wide[c]:
            self.segmented("color%d_square" % c, nv, "square", "color%d.squareIn tables %%d %%d" % c, cs)
        asm = []
        for q0 in need:
            def walk(t):
                """Leaves become kernel checks, inner nodes assembly theorems."""
                nm = "color%d_search_%d_p%s" % (c, q0, "".join("_%d" % i for i in t[1]))
                if t[0] == "leaf":
                    est = search_seconds(*t[2:]) + THEOREM_SECONDS
                    self.checks.append((
                        "-- %d nodes, %d closed walks, %d cuts\ntheorem %s :\n%s\n  decide +kernel"
                        % (t[2], t[3], t[4], nm,
                           search_stmt("color%d.searchSub%s" % (c, R), q0, t[1], None, " = true := by")),
                        est, {c}))
                    return nm
                # the small subtrees below this node are checked together
                names, bins = {}, []
                for k in t[2]:
                    if k[0] == "leaf":
                        wt = max(1, weight(*k[2:]))
                        if not bins or bins[-1][0] + wt > SEARCH_CAP:
                            bins.append([0, []])
                        bins[-1][0] += wt
                        bins[-1][1].append(k)
                    else:
                        names[k[1][-1]] = walk(k)
                for gi, (_, ks) in enumerate(bins):
                    gn = "%s_g%d" % (nm, gi)
                    tot = [sum(k[j] for k in ks) for j in (2, 3, 4)]
                    est = search_seconds(*tot) + THEOREM_SECONDS
                    self.checks.append((
                        "-- %d nodes, %d closed walks, %d cuts\ntheorem %s :\n%s\n  decide +kernel"
                        % (tot[0], tot[1], tot[2], gn,
                           search_stmt("color%d.searchSubs%s" % (c, R), q0, t[1],
                                       [k[1][-1] for k in ks], " = true := by")), est, {c}))
                    for k in ks:
                        names[k[1][-1]] = ("color%d.searchSub%s_of_searchSubs%s tables %s (by decide)"
                                           % (c, R, R, gn))
                names = [names[i] for i in range(len(t[2]))]
                lines, cur = [], "      exacts ["
                for i, x in enumerate(names):
                    piece = x + ("," if i + 1 < len(names) else "]")
                    if len(piece) > 88:
                        # a long name: the lemma on one line, its arguments on the next
                        head, tail = piece.split(" tables ", 1)
                        if cur.strip():
                            lines.append(cur.rstrip())
                        lines.append("        " + head + " tables")
                        cur = "          " + tail + " "
                        continue
                    if len(cur) + len(piece) + 1 > 98:
                        lines.append(cur.rstrip())
                        cur = "        "
                    cur += piece + " "
                lines.append(cur.rstrip())
                body = ("color%d.searchSub%s_of_children tables color%d_adj_length fun i hi => by\n"
                        "      interval_cases i\n%s" % (c, R, c, "\n".join(lines)))
                if t[1]:
                    asm.append("theorem %s :\n%s\n  %s\n"
                               % (nm, search_stmt("color%d.searchSub%s" % (c, R), q0, t[1], None,
                                                  " = true :="), body))
                else:
                    asm.append("theorem color%d_search_%d : color%d.searchCheck%s tables %d = true :=\n"
                               "  color%d.searchCheck%s_of_searchSub%s tables (by decide +kernel) (by decide +kernel)\n"
                               "    (%s)\n" % (c, q0, c, R, q0, c, R, R, body))
                return nm
            tree = K["plans"][q0]
            if tree[0] == "leaf":
                est = search_seconds(*stats[q0]) + THEOREM_SECONDS
                self.checks.append(("-- %d nodes, %d closed walks, %d cuts\n" % stats[q0] +
                                    "theorem color%d_search_%d : color%d.searchCheck%s tables %d = true := by\n  decide +kernel"
                                    % (c, q0, c, R, q0), est, {c}))
            else:
                walk(tree)
            if self.rest[c]:
                sn = K["short"][q0]
                est = sn[0] * RATE["node"] + sn[2] * BALL_SECONDS + THEOREM_SECONDS
                self.checks.append(("-- %d nodes, %d closed walks, %d balls\n" % sn +
                                    "theorem color%d_short_%d : color%d.shortCheck tables %d = true := by\n  decide +kernel"
                                    % (c, q0, c, q0), est, {c}))
        if asm:
            asm.insert(0, "theorem color%d_adj_length : ∀ v, (color%d.adj v).length ≤ %d :=\n"
                          "  fun _ => length_unpackAdjGo_le _ _ _ _\n" % (c, c, dmax))
        self.asm[c] = "\n".join(asm) + ("\n" if asm else "")
        for j, t0 in enumerate(need):
            self.segmented("color%d_step_%d" % (c, j), ne, "step",
                           "color%d.stepIn tables %d %d %%d %%d" % (c, j, t0), cs)
        self.sclass[c] = sclass
        self.need[c] = need
        print("  color %d: ne=%d w=%d dmax=%d sig bits %d (max %d) pre %s; dfs nodes %d, closed walks %d"
              % (c, ne, w, dmax, len(idxs), max(offs[i + 1] - offs[i] for i in range(ne)),
                 "ball %d/%d bits" % (nb_, len(pidxs)), sum(x[0] for x in stats),
                 sum(x[1] for x in stats)))
        print("    per start (nodes, closed):", " ".join("%d/%d" % st[:2] for st in stats),
              " walks settled by nested cuts so far:", getattr(self, "cuts", 0))
        if self.rest[c]:
            print("    short searches (nodes, closed, balls):",
                  " ".join("%d/%d/%d" % K["short"][q0] for q0 in need))

    # --------------------------------------- mirror of the Lean-side search
    def simulate(self, K):
        nv, per = self.nv, self.per
        ne, left, right, sig, adj = K["ne"], K["left"], K["right"], K["sig"], K["adj"]
        lim, sys_ = K["lim"], K["sys"]
        rest = lim >= sys_ + 5
        assert sys_ <= lim + 1 and lim < sys_ + (12 if rest else 5), (lim, sys_)
        if lim >= sys_ + 3:
            # mirror of `SquareOK`: no vertex is reached twice in two steps
            for u in range(nv):
                if self.code.vcol[u] == K["a"]:
                    two = [w for e, v in adj[u] for e2, w in adj[v] if e2 != e]
                    assert len(set(two)) == len(two), "cycle of length four"
        stats, plans, shorts = [], [], {}
        etab, need = K["etab"], K["need"]
        for t0, d0, d1, pre in zip(need, K["d0"], K["d1"], K["pre"]):
            for e in range(ne):
                if etab[e] < t0:
                    continue
                for u, v in ((left[e], right[e]), (right[e], left[e])):
                    assert d0[u] <= d0[v] + 1
                    assert d1[u] <= (d1[v] if pre[u] ^ sig[e] == pre[v] else d0[v]) + 1
        for q0 in range(per):
            if q0 not in need:
                stats.append((0, 0, 0))
                plans.append(None)
                continue
            j = K["sclass"][q0]
            d0, d1, pre = K["d0"][j], K["d1"][j], K["pre"][j]
            e0 = K["num"][q0]
            s, v0 = left[e0], right[e0]
            assert pre[s] == 0 and d0[s] == 0
            # mirror of the filter in `ColorTables.searchData`
            fadj = [[(e, u) for e, u in row if etab[e] >= q0] for row in adj]
            cnt = [0, 0, 0]

            def ok(acc):
                labs = {}
                lab = lambda f: labs.get(f, f)
                for e in acc:
                    la, lb = lab(K["fL"][e]), lab(K["fR"][e])
                    if la != lb:
                        for k in list(labs):
                            if labs[k] == lb:
                                labs[k] = la
                    labs[K["fL"][e]] = la
                    labs[K["fR"][e]] = la
                els = [lab(K["fL"][e]) for e in acc]
                R = [r for r in dict.fromkeys(els) if els.count(r) % 2 == 1]
                if sys_ > len(acc):
                    return 0
                if lim < len(acc) + len(R):
                    return 1
                if rest:
                    got = self.cut_skip(K, acc)
                    cnt[2] += 1 if got else 0
                    return got
                # nested odd cuts (mirror of `okCut`): an odd component, then
                # (lim - length) / 2 times the previous cut with its neighbors
                comp = {}
                for f, r in labs.items():
                    comp.setdefault(r, set()).add(f)
                for seed in R:
                    cut, good = set(comp[seed]), True
                    for _ in range((lim - len(acc)) // 2):
                        nxt = set(cut)
                        for f in cut:
                            for q in self.star[f]:
                                g = self.code.tri[self.code.nb[q][K["c"]]][K["c"]]
                                nxt |= comp.get(lab(g), {g})
                        if sum(1 for e in acc if K["fL"][e] in nxt) % 2 != 1:
                            good = False
                            break
                        cut = nxt
                    if good:
                        cnt[2] += 1
                        return 2 + (lim - len(acc)) // 2
                return 0

            okc = {}

            def okm(acc):
                key = tuple(acc)
                if key not in okc:
                    okc[key] = ok(acc)
                return okc[key]

            def dfs(b, v, sg, vis, acc):
                """Mirror of `SearchData.dfs`: (nodes, closed walks, cuts) below."""
                nodes, closed, cuts = 1, 0, 0
                if b == 0:
                    return nodes, closed, cuts
                for e, u in fadj[v]:
                    s2 = sg ^ sig[e]
                    if u == s:
                        if s2 != 0:
                            closed += 1
                            assert okm([e] + acc), ("failing closed walk", [e] + acc)
                            cuts += okm([e] + acc) - 1
                    elif u in vis:
                        continue
                    elif b - 1 < (d1[u] if s2 == pre[u] else d0[u]):
                        continue
                    else:
                        x, y, z = dfs(b - 1, u, s2, vis | {u}, [e] + acc)
                        nodes += x
                        closed += y
                        cuts += z
                return nodes, closed, cuts

            def plan(b, v, sg, vis, acc, path):
                """Cut the search into subtrees: mirror of `SearchData.dfsSub`."""
                nodes, closed, cuts = dfs(b, v, sg, vis, acc)
                if weight(nodes, closed, cuts) <= SEARCH_CAP or b == 0:
                    return ("leaf", path, nodes, closed, cuts)
                kids = []
                for i in range(K["dmax"]):
                    if i >= len(fadj[v]):
                        kids.append(("leaf", path + [i], 0, 0, 0))
                        continue
                    e, u = fadj[v][i]
                    s2 = sg ^ sig[e]
                    if u == s:
                        kids.append(("leaf", path + [i], 0, 1 if s2 else 0,
                                     okm([e] + acc) - 1 if s2 else 0))
                    elif u in vis or b - 1 < (d1[u] if s2 == pre[u] else d0[u]):
                        kids.append(("leaf", path + [i], 0, 0, 0))
                    else:
                        kids.append(plan(b - 1, u, s2, vis | {u}, [e] + acc, path + [i]))
                return ("node", path, kids)
            stats.append(dfs(lim - 1, v0, sig[e0], {v0}, [e0]))
            plans.append(plan(lim - 1, v0, sig[e0], {v0}, [e0], []))
            self.cuts = getattr(self, 'cuts', 0) + cnt[2]
            if rest:
                shorts[q0] = self.short_search(K, q0, fadj)
        K["plans"] = plans
        K["short"] = shorts
        return stats

    def cut_skip(self, K, acc):
        """Mirror of `okCutSkip`: 0, or 1 + the work of the cuts in units of
        one cut of the other regime."""
        fL, fR, c, lim = K["fL"], K["fR"], K["c"], K["lim"]
        tri, nb = self.code.tri, self.code.nb
        comps = []                      # mirror of `addComp`: newest first
        for e in reversed(acc):
            a, b = fL[e], fR[e]
            fs, par = {a, b}, 1
            for x in comps:
                if a in x[0] or b in x[0]:
                    fs, par = fs | x[0], par ^ x[1]
            comps = [(fs, par)] + [x for x in comps if not (a in x[0] or b in x[0])]
        owner = {f: x[0] for x in comps for f in x[0]}

        def odd(cut):
            return sum(1 for e in acc if fL[e] in cut) % 2 == 1
        r = (lim - len(acc)) // 2
        work = 0
        for fs, par in comps:
            if not par:
                continue
            assert odd(fs)
            # the seed counts for one cut; `r` more among the next `r + 1` sets
            cut, k, fuel = set(fs), r, r + 1
            while k and fuel:
                fuel -= 1
                work += len(cut)
                nxt = set(cut)
                for f in cut:
                    for q in self.star[f]:
                        g = tri[nb[q][c]][c]
                        nxt |= owner.get(g, {g})
                if odd(nxt):
                    k -= 1
                cut = nxt
            if k == 0:
                return 2 + work // CUT_UNIT
        return 0

    def short_search(self, K, q0, fadj):
        """Mirror of `shortCheck`: all the closed walks through the base edge
        of at most `lim - sys` edges, each checked as by `okShort`. Returns
        (nodes, closed walks, balls computed)."""
        left, right, fL, fR, c = K["left"], K["right"], K["fL"], K["fR"], K["c"]
        tri, nb = self.code.tri, self.code.nb
        e0 = K["num"][q0]
        s, v0 = left[e0], right[e0]
        balls, cnt = {}, [0, 0]

        def ball(u, rho):
            if (u, rho) not in balls:
                b = {u}
                for _ in range(rho):
                    b = b | {tri[nb[q][c]][c] for f in b for q in self.star[f]}
                balls[(u, rho)] = b
            return balls[(u, rho)]

        def ok(acc):
            if len(acc) % 2:
                return False
            for e in acc:
                for u in (fL[e], fR[e]):
                    bl = ball(u, len(acc) // 4)
                    if all(fL[x] in bl and fR[x] in bl for x in acc):
                        return True
            return False

        def dfs(b, v, sg, vis, acc):
            cnt[0] += 1
            if b == 0:
                return
            for e, u in fadj[v]:
                s2 = sg ^ (1 if e == e0 else 0)
                if u == s:
                    if s2 != 0:
                        cnt[1] += 1
                        assert ok([e] + acc), ("short closed walk not in a ball", [e] + acc)
                elif u not in vis:
                    dfs(b - 1, u, s2, vis | {u}, [e] + acc)
        dfs(K["lim"] - K["sys"] - 1, v0, 1, {v0}, [e0])
        return (cnt[0], cnt[1], len(balls))

    # -------------------------------------------------------------- witness
    def witness(self, d):
        code = self.code
        xs = [string_logical(code, C) for C in range(3)]
        C = min(range(3), key=lambda c: len(xs[c]))
        x = xs[C]
        assert len(x) == d and syndrome_zero(code, x)
        z = None
        for C2 in range(3):
            if C2 == C:
                continue
            for h in range(len(code.tab)):
                act = left_action(code, h)
                cand = {act(q) for q in xs[C2]}
                if len(x & cand) % 2:
                    z = cand
                    break
            if z:
                break
        assert z and syndrome_zero(code, z)
        for nm, s, doc in (("witnessX", x, "A logical operator of weight %d." % d),
                           ("witnessZ", z, "A zero-syndrome chain meeting `witnessX` oddly.")):
            self.emit("/-- %s -/" % doc)
            self.emit("def %s : List ℕ := [" % nm)
            vals = sorted(s)
            for i in range(0, len(vals), 10):
                self.emit("    " + ", ".join(map(str, vals[i:i + 10])) + ("," if i + 10 < len(vals) else ""))
            self.emit("  ]")
            self.emit()


def main():
    spec, L, name, outdir = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
    colors = [int(x) for x in sys.argv[5].split(",")]
    quoted = sys.argv[6] if len(sys.argv) > 6 else ""
    os.makedirs(outdir, exist_ok=True)
    for fn in os.listdir(outdir):
        if fn.endswith(".lean"):
            os.remove(os.path.join(outdir, fn))
    g = Gen(spec, L, name)
    code = g.code
    dres, dstr, sres, sshr = code.bounds()
    print("%s L=%d: n=%d nv=%d b1=%d per=%d dres=%d dstring=%d R-systoles %s" % (
        spec, L, code.n, code.nv, code.b1, code.per, dres, dstr, sres))
    mod = "QEC.Stabilizer.Codes.HyperbolicColor.%s." % name
    lib = "QEC.Stabilizer.Framework.ColorSurface.Certificate."
    total = 0
    g.header("Tables of the color code `%s`, side length %d" % (spec, L),
             "The triangulation\n(%d triangles, %d vertices), its symmetries, the rank certificate and the\nwitnesses of the distance %d." % (code.n, code.nv, dstr),
             [lib + "Instance", lib + "RankTables"])
    g.base()
    g.sym()
    g.rank()
    # with a symmetry that moves the first color, its certificate is enough
    pi = None if os.environ.get("HYPCOLOR_TWO") else g.colorsym(colors[0])
    if pi is not None:
        colors = colors[:1]
    g.witness(dstr)
    total += g.write(outdir, "Data.lean")
    for c in colors:
        rest = dstr - 2 >= sres[c] + 5
        g.header("Certificate of the color %d of the color code `%s`, side length %d" % (c, spec, L),
                 "The edge numbering,\nthe signatures with their tree-cotree certificate, and the potentials of\nthe cycle searches.",
                 [lib + "Instance"] + ([lib + "ColorTablesRestSound"] if rest else []))
        g.color(c, dstr - 2, sres[c])
        total += g.write(outdir, "Color%dData.lean" % c)
    # pack the checks into files of bounded estimated time
    files, cur, cur_t, cur_c = [], [], 0.0, set()
    for text, est, cs in g.checks:
        if cur and cur_t + est > FILE_SECONDS:
            files.append((cur, cur_t, cur_c))
            cur, cur_t, cur_c = [], 0.0, set()
        cur.append(text)
        cur_t += est
        cur_c |= cs
    files.append((cur, cur_t, cur_c))
    for i, (texts, est, cs) in enumerate(files):
        g.header("Kernel checks %d of the color code `%s`, side length %d" % (i + 1, spec, L),
                 "Each theorem is one\nrange of a check; see `Code` for what they establish. Estimated time %d s." % est,
                 [mod + "Data"] + [mod + "Color%dData" % c for c in sorted(cs)])
        for t in texts:
            g.emit(t)
            g.emit()
        total += g.write(outdir, "Check%02d.lean" % (i + 1))
    # assembly
    c1 = colors[0]
    P = dict(name=name, spec=spec, L=L, n=code.n, nv=code.nv, d=dstr, lim=dstr - 2, c1=c1,
             quoted=quoted, k=g.k)
    P["imports"] = "\n".join("public import %sCheck%02d" % (mod, i + 1) for i in range(len(files)))
    P["tables_valid"] = g.joined("tables", "tables.ok_of_checkIn")
    P["sym_valid"] = g.joined("sym", "sym.ok_of_checkIn tables")
    P["rank_valid"] = g.joined("rank", "rank.ok_of_checkIn tables")
    P["searchdoc"] = ("  tree-cotree certificate and the search over the simple nontrivial cycles of\n"
                      "  the restricted lattice of length at most `%d` through a base edge, each\n"
                      "  settled by its odd components or by nested odd cuts;" % (dstr - 2))
    if g.rest[c1]:
        assert pi is not None, "two searches: only with a symmetry of the colors"
        P["searchdoc"] = (
            "  tree-cotree certificate and two searches through a base edge of the\n"
            "  restricted lattice: over the simple nontrivial cycles of length at most\n"
            "  `%d`, each settled by its odd components or by nested cuts, and over all\n"
            "  the cycles of length at most `%d`, each shown to lie in a small ball. The\n"
            "  restriction of a chain of weight at most `%d` consists of one of the\n"
            "  former and at most one of the latter, and the bounds allow for it;"
            % (dstr - 2, dstr - 2 - sres[c1], dstr - 2))
    if pi is None:
        c2 = colors[1]
        P["colordoc"] = ("* `color%d_valid`, `color%d_valid`: for the colors `%d` and `%d`, the"
                         % (c1, c2, c1, c2))
        P["extra"] = ""
        P["distance"] = ("Tables.hasCodeDistance (X := witnessX) (Z := witnessZ) tables_valid sym_valid\n"
                         "    color%d_valid color%d_valid (by decide) (by decide) (by decide) (by decide)"
                         % (c1, c2))
    else:
        P["colordoc"] = ("* `colorsym_valid`: a symmetry of the triangulation that moves the color `%d`\n"
                         "  to the color `%d`, so that one color certificate is enough;\n"
                         "* `color%d_valid`: for the color `%d`, the" % (c1, pi[c1], c1, c1))
        P["extra"] = ("theorem colorsym_valid : colorsym.Valid tables :=\n"
                      "  ⟨by decide +kernel,\n    %s⟩\n\n"
                      % g.joined("colorsym", "colorsym.ok_of_checkIn tables").replace("\n", "\n  "))
        P["distance"] = ("Tables.hasCodeDistance_of_colorSym%s (X := witnessX) (Z := witnessZ) tables_valid\n"
                         "    sym_valid color%d_valid colorsym_valid (by decide +kernel) (by decide) (by decide)"
                         % ("_rest" if g.rest[c1] else "", c1))
    blocks = []
    for c in colors:
        Q = dict(c=c, per=code.per)
        for part in ("edge", "dart", "vertex", "star"):
            Q[part] = g.joined("color%d_%s" % (c, part), "color%d.ok_of_%sIn tables" % (c, part))
        Q["hlim"] = "Or.inl (by decide)"
        Q["square"] = g.asm[c]
        if g.wide[c]:
            Q["hlim"] = "Or.inr ⟨by decide, color%d_square⟩" % c
            Q["square"] += ("theorem color%d_square : ∀ u < tables.nv, color%d.SquareOK tables u :=\n  %s\n\n"
                           % (c, c, g.joined("color%d_square" % c, "color%d.ok_of_squareIn tables" % c)))
        Q["cases"] = "\n".join(
            (("  · exact fun _ => color%d.startRestOK_of_searchCheck tables (by decide +kernel)\n"
              "      (by decide +kernel) color%d_search_%d color%d_short_%d color%d_step_%d"
              % (c, c, q0, c, q0, c, g.sclass[c][q0])) if g.rest[c] else
             ("  · exact fun _ => color%d.startOK_of_searchCheck tables (by decide +kernel)\n"
              "      (by decide +kernel) color%d_search_%d color%d_step_%d"
              % (c, c, q0, c, g.sclass[c][q0]))) if q0 in g.need[c] else
            "  · exact fun h => absurd h (by decide +kernel)"
            for q0 in range(code.per))
        Q["steps"] = "\n".join(STEP_BLOCK % dict(c=c, j=j, t=t0, proof=g.joined(
            "color%d_step_%d" % (c, j), "color%d.ok_of_stepIn tables" % c))
            for j, t0 in enumerate(g.need[c]))
        blocks.append((COLOR_BLOCK_REST if g.rest[c] else COLOR_BLOCK) % Q)
    P["blocks"] = "\n".join(blocks)
    with open(os.path.join(outdir, "Code.lean"), "w") as f:
        f.write(CODE_TEMPLATE % P)
    est_total = sum(e for _, e, _ in g.checks)
    print("wrote %s: %d check files, %.1f MB, estimated %d s of kernel checks (largest file %d s), k = %d"
          % (outdir, len(files), total / 1e6, est_total, max(e for _, e, _ in files), g.k))


STEP_BLOCK = """theorem color%(c)d_step_%(j)d : ∀ e < color%(c)d.ne, color%(c)d.etab e < %(t)d ∨
    (color%(c)d.StepOK %(j)d (color%(c)d.left tables e) (color%(c)d.right tables e)
        (color%(c)d.sig e) ∧
      color%(c)d.StepOK %(j)d (color%(c)d.right tables e) (color%(c)d.left tables e)
        (color%(c)d.sig e)) :=
  %(proof)s
"""

COLOR_BLOCK = """theorem color%(c)d_edge : ∀ e < color%(c)d.ne, color%(c)d.EdgeOK tables e :=
  %(edge)s

theorem color%(c)d_dart : ∀ q < tables.n, color%(c)d.DartOK tables q :=
  %(dart)s

theorem color%(c)d_vertex : ∀ f < tables.nv, color%(c)d.VertexOK tables f :=
  %(vertex)s

theorem color%(c)d_star : ∀ f < tables.nv, color%(c)d.StarOK tables f :=
  %(star)s

%(square)s%(steps)s
theorem color%(c)d_start : ∀ q0 < sym.per,
    q0 %% color%(c)d.per ≤ tables.nb color%(c)d.c q0 %% color%(c)d.per →
      color%(c)d.StartOK tables q0 := by
  intro q0 hq0
  change q0 < %(per)d at hq0
  interval_cases q0
%(cases)s

theorem color%(c)d_valid : color%(c)d.Valid tables sym.per :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    %(hlim)s, color%(c)d_edge, color%(c)d_dart, color%(c)d_vertex, color%(c)d_star,
    color%(c)d_start⟩
"""

_VALID = """theorem color%(c)d_valid : color%(c)d.Valid tables sym.per :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    %(hlim)s, color%(c)d_edge, color%(c)d_dart, color%(c)d_vertex, color%(c)d_star,
    color%(c)d_start⟩
"""
assert _VALID in COLOR_BLOCK and "color%(c)d.StartOK tables q0" in COLOR_BLOCK
COLOR_BLOCK_REST = COLOR_BLOCK.replace("color%(c)d.StartOK tables q0", "color%(c)d.StartRestOK tables q0").replace(
    _VALID, """theorem color%(c)d_valid : color%(c)d.ValidRest tables sym.per :=
  ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, color%(c)d_square, color%(c)d_edge, color%(c)d_dart, color%(c)d_vertex,
    color%(c)d_star, color%(c)d_start⟩
""")

CODE_TEMPLATE = """module

%(imports)s

/-!
# The semi-hyperbolic color code `%(spec)s`, side length %(L)d: `[[%(n)d, %(k)d, %(d)d]]`

Generated by `scripts/hypcolor/gen.py`; do not edit. The color code of the
tiling `%(spec)s` of arXiv:2610.03682 with side length %(L)d, on %(n)d qubits.
%(quoted)s

`stabilizerCodeWithDistance` gives its parameters `[[%(n)d, %(k)d, %(d)d]]`.
Everything is checked by the kernel from the tables of `Data` and
`Color<c>Data`, in the theorems of the `Check` files:

* `tables_valid`, `sym_valid`: the tables describe a colored triangulation
  with three automorphisms that move every triangle into the base triangle;
%(colordoc)s
%(searchdoc)s
* `witnessX`, `witnessZ`: a zero-syndrome chain of weight `%(d)d` and a
  zero-syndrome chain meeting it in an odd number of qubits;
* `rank_valid`: a peeling order on the vertices, which gives the number of
  logical qubits.
-/

@[expose] public section

namespace Quantum.Stabilizer.HyperbolicColor.%(name)s

open ColorSurface StabilizerGroup

theorem tables_valid : tables.Valid :=
  %(tables_valid)s

theorem sym_valid : sym.Valid tables :=
  %(sym_valid)s

theorem rank_valid : rank.Valid tables :=
  %(rank_valid)s

%(extra)s%(blocks)s
/-- The colored triangulation: %(n)d triangles, %(nv)d vertices. -/
noncomputable def triangulation : ColorTriangulation := Tables.toTriangulation tables_valid

/-- The checks have rank `%(nv)d - 2`: the code has `%(k)d` logical qubits. -/
theorem finrank_H1 : Module.finrank (ZMod 2) triangulation.homologicalCode.H1 = %(k)d :=
  (Tables.finrank_H1 tables_valid rank_valid (by decide)).trans (by decide)

/-- The color code: %(n)d qubits, %(k)d logical qubits. Its stabilizer group is
generated by the X check and the Z check of every vertex. -/
noncomputable def stabilizerCode : StabilizerCode %(n)d %(k)d :=
  triangulation.stabilizerCodeOfFinrank finrank_H1

/-- The stabilizer group is that of the chain complex of the triangulation. -/
theorem stabilizerCode_toStabilizerGroup :
    stabilizerCode.toStabilizerGroup =
      triangulation.homologicalCode.homologicalStabilizerGroup := rfl

/-- The lower and the upper bound for the chain-complex form of the code. -/
theorem triangulation_hasCodeDistance : HasCodeDistance triangulation.stabilizerCode %(d)d :=
  %(distance)s
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- The color code has distance `%(d)d`. -/
theorem hasCodeDistance : HasCodeDistance stabilizerCode %(d)d :=
  triangulation.hasCodeDistance_stabilizerCodeOfFinrank finrank_H1 triangulation_hasCodeDistance

/-- The color code with its parameters `[[%(n)d, %(k)d, %(d)d]]`. -/
noncomputable def stabilizerCodeWithDistance : StabilizerCodeWithDistance %(n)d %(k)d %(d)d where
  toStabilizerCode := stabilizerCode
  hasDistance := hasCodeDistance

end Quantum.Stabilizer.HyperbolicColor.%(name)s
"""

if __name__ == "__main__":
    main()
