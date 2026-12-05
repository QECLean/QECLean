"""Generate the kernel-checked certificate of a semi-hyperbolic color code.

    python3 scripts/hypcolor/gen.py SPEC L NAME OUTDIR "doc line"

SPEC and L are a tiling spec and a side length as in tools/hypdist/codes.txt,
NAME is the Lean namespace and OUTDIR the directory of the instance. The
construction of the tiling is imported from tools/hypdist (HYPDIST environment
variable; default: the untracked directory of the main checkout). Nothing
computed here is trusted: every table written is re-checked by the kernel.
The asserts and `simulate` mirror the Lean checks so that a bad certificate is
caught here rather than by a slow build.

Only the tiling is written out as tables. A code of side 2 or 4 is the color
code of the tiling subdivided once or twice: its triangulation is computed in
Lean from the tables of the tiling (`Tables.subdivide`), and so are the walks
around its vertices, the adjacency lists of its restricted lattices and the
signatures of its edges. What is stored at the fine level is the potentials of
the cycle searches, on the ball around the base that the searches can reach.

Files written to OUTDIR:

  Data.lean       the tiling, its symmetries, the tree-cotree certificates,
                  the potentials of the searches, the witnesses
  Check<k>.lean   the kernel checks, cut into ranges and packed into files
                  of bounded estimated running time
  Code.lean       the assembly: validity, k, the distance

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
# a table block is written as pieces of 92 hexadecimal digits (`packChunks`)
CHUNK_BITS = 368
# estimated kernel seconds per item of each check, and per theorem: the times
# measured on a 16 GB laptop (per theorem, with `-Dprofiler=true`, on C12180,
# C12288, C21504, C78336, C97152b and C124800), with a fifth added. A lookup in
# the table of a subdivision costs little more than one in a stored table.
RATE = dict(tables=0.0021, sym=0.0018, vertex=0.0021, conn=0.00016, deg=0.00004, digon=0.00016,
            sides=0.0006, side=0.00013, colorsym=0.00042, edge=0.00026, key=0.00025,
            dart=0.00016, tree=0.00026, star=0.0025, slot=0.00008, near=0.0025, square=0.0045,
            node=0.0030, closed=0.014, cut=0.02)
THEOREM_SECONDS = 0.1
# The kernel retains every intermediate term of one theorem: megabytes per
# item. A range is cut so that one theorem stays below SEG_MB.
MEM = dict(tables=1.0, sym=0.8, vertex=0.6, conn=0.1, deg=0.05, digon=0.2, sides=0.5, side=0.2,
           colorsym=0.6, edge=0.4, key=0.3, dart=0.3, tree=0.3, star=0.6, slot=0.1, near=2.0,
           square=4.0)
SEG_MB = float(os.environ.get("HYPCOLOR_SEG_MB", "450"))
SEG_SECONDS = float(os.environ.get("HYPCOLOR_SEG", "40"))
FILE_SECONDS = float(os.environ.get("HYPCOLOR_FILE", "75"))
# A search is cut into subtrees of at most this many nodes, a closed walk
# counting for 8: the kernel keeps its terms until the theorem ends.
SEARCH_CAP = int(os.environ.get("HYPCOLOR_SEARCH", "2000"))
# In the regime of two cycles (`lim >= sys + 5`) the nested cuts grow large:
# their cost is counted by the vertices they walk around, this many for the
# time and memory of one cut of the other regime.
CUT_UNIT = 25
REST_CUT_RATE = 0.06
# estimated kernel seconds for one ball of the shrunk lattice (`okShort`)
BALL_SECONDS = 2.0
# whether the searches from the same vertex share their potentials
SHARE = int(os.environ.get("HYPCOLOR_SHARE", "1"))
# the radius of the stored ball, relative to half the length of the walks
RADIUS = int(os.environ.get("HYPCOLOR_RADIUS", "0"))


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
        nxt = ind + "  " if len(ind) < 12 else ind
        return "(seg_join\n%s%s\n%s%s)" % (ind, tree(lo, mid, nxt), ind, tree(mid, hi, nxt))
    out = []
    for line in ("forall_lt_of_seg\n    " + tree(0, len(leaves), "      ")).split("\n"):
        body = line.rstrip(")")
        if len(line) > 96:
            # the closing parentheses of a deep tree on a line of their own
            out.append(body + ")")
            out.append(" " * (len(body) - len(body.lstrip())) + line[len(body) + 1:])
        else:
            out.append(line)
    return "\n".join(out)


# ------------------------------------------------- the tiling and its levels
def relabel(tab):
    """The group table with its elements renumbered breadth first from the
    identity: neighbouring triangles get nearby numbers."""
    order, new = [0], {0: 0}
    for g in order:
        for x in range(3):
            h = tab[g][x]
            if h not in new:
                new[h] = len(order)
                order.append(h)
    assert len(order) == len(tab)
    return [[new[tab[g][x]] for x in range(3)] for g in order]


class Level:
    """A triangulation with a numbering of its sides: the mirror of the Lean
    `Tables` and `SideTables`."""

    def __init__(self, n, nv, nb, tri, col, lrep, deg, ne, snum, sdart, scol):
        self.n, self.nv, self.nb, self.tri, self.col = n, nv, nb, tri, col
        self.lrep, self.deg = lrep, deg
        self.ne, self.snum, self.sdart, self.scol = ne, snum, sdart, scol

    def check(self):
        """Mirror of `Tables.Valid` (without the ranks), `VertexOK` and
        `SideTables.Valid`."""
        n, nv, nb, tri, col = self.n, self.nv, self.nb, self.tri, self.col
        for q in range(n):
            for c in range(3):
                p = nb[q][c]
                assert p < n and nb[p][c] == q and p != q and col[tri[q][c]] == c
                assert all(tri[p][a] == tri[q][a] for a in range(3) if a != c)
                e = self.snum[q][c]
                assert e < self.ne and self.snum[p][c] == e and self.scol[e] == c
                assert self.sdart[e] in (q, p)
        for e in range(self.ne):
            assert self.sdart[e] < n and self.scol[e] < 3
            assert self.snum[self.sdart[e]][self.scol[e]] == e
        cnt = [0] * nv
        for q in range(n):
            for c in range(3):
                cnt[tri[q][c]] += 1
        for v in range(nv):
            r, d = self.lrep[v], self.deg[v]
            assert tri[r][col[v]] == v and d > 0 and d % 2 == 0 and d == cnt[v]
            for y, z in itertools.permutations([x for x in range(3) if x != col[v]]):
                q = r
                for _ in range(d // 2):
                    q = nb[nb[q][y]][z]
                assert q == r, "walk around a vertex"

    def subdivide(self):
        """Mirror of `Tables.subdivide` and `SideTables.subdivide`."""
        n, nv, ne, snum, sdart, scol = self.n, self.nv, self.ne, self.snum, self.sdart, self.scol
        N = 4 * n
        nb, tri, num = [None] * N, [None] * N, [None] * N
        for q in range(n):
            for i in range(4):
                r3, t3, s3 = [0] * 3, [0] * 3, [0] * 3
                for x in range(3):
                    if i == 3:
                        r3[x] = 4 * q + x
                    elif i == x:
                        r3[x] = 4 * q + 3
                    else:
                        r3[x] = 4 * self.nb[q][3 - x - i] + i
                    t3[x] = self.tri[q][x] if i == x else nv + snum[q][x]
                    if i == 3 or i == x:
                        s3[x] = 3 * q + x
                    else:
                        s3[x] = 3 * n + 2 * snum[q][3 - x - i] + (0 if i < x else 1)
                nb[4 * q + i], tri[4 * q + i], num[4 * q + i] = r3, t3, s3
        col = self.col + scol
        lrep = [4 * self.lrep[v] + self.col[v] for v in range(nv)] + [4 * sdart[e] + 3 for e in range(ne)]
        deg = self.deg + [6] * ne
        dart2 = [4 * (e // 3) + 3 for e in range(3 * n)]
        scol2 = [e % 3 for e in range(3 * n)]
        for f in range(ne):
            s = scol[f]
            dart2 += [4 * sdart[f] + 1 - (s + 1) // 2, 4 * sdart[f] + 2 - s // 2]
            scol2 += [2 - s // 2, 1 - (s + 1) // 2]
        return Level(N, nv + ne, nb, tri, col, lrep, deg, 3 * n + 2 * ne, num, dart2, scol2)


def base_level(code):
    """The level of the tiling itself, from the construction of hypdist."""
    n, nv, nb, tri = code.n, code.nv, code.nb, code.tri
    lrep, deg = [None] * nv, [0] * nv
    for q in range(n):
        for c in range(3):
            v = tri[q][c]
            deg[v] += 1
            if lrep[v] is None:
                lrep[v] = q
    h = n // 2
    snum, sdart = [[0] * 3 for _ in range(n)], [0] * (3 * h)
    for x in range(3):
        r = 0
        for q in range(n):
            if q < nb[q][x]:
                snum[q][x] = snum[nb[q][x]][x] = x * h + r
                sdart[x * h + r] = q
                r += 1
        assert r == h
    return Level(n, nv, nb, tri, list(code.vcol), lrep, deg, 3 * h, snum, sdart,
                 [e // h for e in range(3 * h)])


def fine_code(tab, L, lv):
    """The triangulation of a level as a `Code` of hypdist, for its systoles
    and its logical operators: triangle `per * g + t` is the triangle `t` of
    the copy `g` of the base triangle."""
    code = Code.__new__(Code)
    code.tab, code.L = tab, L
    code.n, code.per, code.tri, code.nb = lv.n, L * L, lv.tri, lv.nb
    code.nv, code.vcol, code.vdeg = lv.nv, lv.col, lv.deg
    code.chi = lv.nv - lv.n // 2
    code.b1 = 2 - code.chi
    code._edges, code._sig = {}, None
    return code


class Gen:
    def __init__(self, spec, L, name):
        self.spec, self.L, self.name = spec, L, name
        self.tab = tab = relabel(tiling(spec))
        self.base = lv = base_level(Code(tab, 1))
        lv.check()
        self.levels = [lv]
        while 2 ** (len(self.levels) - 1) < L:
            lv = lv.subdivide()
            lv.check()
            self.levels.append(lv)
        assert 2 ** (len(self.levels) - 1) == L, "the side is a power of two"
        self.fine = lv
        self.code = code = fine_code(tab, L, lv)
        self.n, self.nv, self.per = code.n, code.nv, code.per
        self.k = self.n - 2 * (self.nv - 2)
        assert self.k == 2 * code.b1
        self.M = max(6, max(self.base.deg))
        self.dmax = (self.M + 1) // 2
        self.star = [[] for _ in range(self.nv)]
        for q in range(self.n):
            for c in range(3):
                self.star[lv.tri[q][c]].append(q)
        self.out = []
        self.tabs = {}
        self.checks = []   # (theorem text, estimated seconds)
        self.segs = {}     # key -> list of (theorem name, lo, hi)
        self.wide = {}     # color -> whether the search runs beyond sys + 2
        self.rest = {}     # color -> whether a second cycle is possible (beyond sys + 4)
        self.asm = {}      # color -> the theorems assembling the split searches
        self.need = {}     # color -> the base darts that are searched from
        self.sclass = {}   # color -> the class of potentials of each base dart
        self.ctype = {}    # color -> the least type of each class
        self.sys = {}      # color -> the lower bound on the restricted systole used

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
                chunks.append(x & ((1 << CHUNK_BITS) - 1))
                x >>= CHUNK_BITS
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

    def rank_table(self, name, members, size, rows=1):
        """The sets `members[r]` of numbers below `size` as one table of
        blocks: 32 membership bits, and above them the number of members of
        the earlier blocks (`rankAt`). The block of the position `p` of the
        set `r` is the entry `rows * (p / 32) + r`."""
        nblk = size // 32 + 1
        vals = [0] * (nblk * rows)
        for r, mem in enumerate(members):
            mask = [0] * nblk
            for p in mem:
                assert 0 <= p < size
                mask[p // 32] |= 1 << (p % 32)
            base = 0
            for k in range(nblk):
                vals[rows * k + r] = (base << 32) | mask[k]
                base += bin(mask[k]).count("1")
        self.table(name, vals)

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

    def segmented(self, key, total, kind, stmt):
        """Cut the check `stmt % (lo, hi)` over [0, total) into ranges."""
        rate = RATE[kind]
        size = max(1, min(int(SEG_SECONDS / rate), int(SEG_MB / MEM[kind])))
        names = []
        lo = 0
        while lo < total or not names:
            hi = min(total, lo + size)
            nm = "%s_seg_%d" % (key, len(names))
            self.checks.append(("theorem %s :\n    %s = true := by\n  decide +kernel" % (nm, stmt % (lo, hi)),
                                (hi - lo) * rate + THEOREM_SECONDS))
            names.append((nm, lo, hi))
            lo = hi
            if total == 0:
                break
        self.segs[key] = names

    def joined(self, key, ok):
        """The Lean term proving the condition on [0, total) from the ranges."""
        return join_term(["%s %s" % (ok, nm) for nm, _, _ in self.segs[key]])


    # ------------------------------------------- the tiling and its symmetry
    def tiling_tables(self):
        lv = self.base
        n, nv, nb, tri = lv.n, lv.nv, lv.nb, lv.tri
        self.wq, self.wv = wq, wv = bits(n - 1), bits(nv - 1)
        self.table("nbTab", [nb[q][c] for q in range(n) for c in range(3)], wq)
        self.table("vtxTab", [tri[q][c] for q in range(n) for c in range(3)], wv)
        self.table("colTab", lv.col, 2)
        star = [[] for _ in range(nv)]
        for q in range(n):
            for c in range(3):
                star[tri[q][c]].append(q)
        lrank = [[0] * 3 for _ in range(n)]
        for f in range(nv):
            c = lv.col[f]
            dist = {lv.lrep[f]: 0}
            dq = deque([lv.lrep[f]])
            while dq:
                q = dq.popleft()
                for a in range(3):
                    if a != c and nb[q][a] not in dist:
                        dist[nb[q][a]] = dist[q] + 1
                        dq.append(nb[q][a])
            assert len(dist) == len(star[f])
            for q, d in dist.items():
                lrank[q][c] = d
        self.table("lrankTab", [lrank[q][c] for q in range(n) for c in range(3)])
        self.table("lrepTab", lv.lrep, wq)
        self.table("degTab", lv.deg)
        self.emit("/-- The tiling: %d triangles, %d vertices. -/" % (n, nv))
        self.emit("def tables0 : Tables where")
        self.emit("  n := %d" % n)
        self.emit("  nv := %d" % nv)
        self.emit("  nb := fun c q => " + self.look("nbTab", "Nat.add (Nat.mul 3 q) c"))
        self.emit("  vtx := fun c q => " + self.look("vtxTab", "Nat.add (Nat.mul 3 q) c"))
        self.emit("  col := fun f => " + self.look("colTab", "f"))
        self.emit("  lrep := fun f => " + self.look("lrepTab", "f"))
        self.emit("  lrank := fun c q => " + self.look("lrankTab", "Nat.add (Nat.mul 3 q) c"))
        self.emit()
        self.emit("/-- The number of triangles around a vertex of the tiling. -/")
        self.emit("def deg0 (v : ℕ) : ℕ := " + self.look("degTab", "v"))
        self.emit()
        self.segmented("tables0", n, "tables", "tables0.checkIn %d %d")
        self.segmented("vertex0", nv, "vertex", "tables0.vertexIn deg0 %d %d")
        self.segmented("deg0", nv, "deg", "Tables.degIn deg0 %d %%d %%d" % self.M)
        self.segmented("digon0", n, "digon", "tables0.digonIn %d %d")
        # the automorphisms: left multiplication by the three generators
        tab = self.tab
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
            auts.append([img[g] for g in range(n)])
        # the word length: a rank that some generator decreases, on either side
        wl = [None] * n
        wl[0] = 0
        dq = deque([0])
        while dq:
            g = dq.popleft()
            for y in range(3):
                if wl[tab[g][y]] is None:
                    wl[tab[g][y]] = wl[g] + 1
                    dq.append(tab[g][y])
        for q in range(n):
            assert q == 0 or any(wl[auts[x][q]] < wl[q] for x in range(3))
            assert q == 0 or any(wl[nb[q][x]] < wl[q] for x in range(3))
            for x in range(3):
                assert auts[x][auts[x][q]] == q
                assert all(auts[x][nb[q][c]] == nb[auts[x][q]][c] for c in range(3))
        # The triangles are the elements of a group, the neighbors of `q` are
        # its products `q * x` with three generators, and the automorphisms
        # are `q ↦ x * q`, which is `(q⁻¹ * x)⁻¹`: one table of inverses.
        inv = [None] * n
        inv[0] = 0
        dq = deque([0])
        while dq:
            g = dq.popleft()
            for y in range(3):
                if inv[tab[g][y]] is None:
                    inv[tab[g][y]] = auts[y][inv[g]]
                    dq.append(tab[g][y])
        aut3 = [[inv[nb[inv[q]][c]] for q in range(n)] for c in range(3)]
        assert sorted(aut3) == sorted(auts), "the automorphisms from the inverses"
        self.table("invTab", inv, wq)
        self.table("arankTab", wl)
        self.emit("/-- The inverse of a triangle, for the group structure in which the neighbors")
        self.emit("of `q` are its products `q * x` with three generators `x`. -/")
        self.emit("def inv0 (q : ℕ) : ℕ := " + self.look("invTab", "q"))
        self.emit()
        self.emit("/-- Three automorphisms of the tiling, `q ↦ x * q`, and the orbit certificate:")
        self.emit("the rank of a triangle is its distance from the triangle `0`. -/")
        self.emit("def sym0 : SymTables where")
        self.emit("  aut := fun g q => inv0 (tables0.nb g (inv0 q))")
        self.emit("  per := 1")
        self.emit("  arank := fun q => " + self.look("arankTab", "q"))
        self.emit()
        self.segmented("sym0", n, "sym", "sym0.checkIn tables0 %d %d")
        self.segmented("conn0", n, "conn", "tables0.connIn sym0.arank %d %d")
        if self.L > 1:
            h = n // 2
            self.rank_table("sideTab", [[q for q in range(n) if q < nb[q][c]] for c in range(3)], n, 3)
            self.table("sdartTab", lv.sdart, wq)
            self.emit("/-- The rank of the triangle `p` among the triangles smaller than their")
            self.emit("neighbor across the side of the color `c`. -/")
            self.emit("def sideRank (c p : ℕ) : ℕ :=")
            self.emit("  rankAt (%s)" % self.look("sideTab", "Nat.add (Nat.mul 3 (Nat.div p 32)) c", "      "))
            self.emit("    (Nat.mod p 32)")
            self.emit()
            self.emit("/-- The sides of the tiling: those of the color `c` are numbered from")
            self.emit("`%d * c`, in the order of their smaller triangles. -/" % h)
            self.emit("def sides0 : SideTables where")
            self.emit("  ne := %d" % lv.ne)
            self.emit("  num := fun c q => Nat.add (Nat.mul %d c) (sideRank c (Nat.min q (tables0.nb c q)))" % h)
            self.emit("  dart := fun e => " + self.look("sdartTab", "e"))
            self.emit("  scol := fun e => Nat.div e %d" % h)
            self.emit()
            self.segmented("sides0", n, "sides", "sides0.checkIn tables0 %d %d")
            self.segmented("sides0s", lv.ne, "side", "sides0.sideIn tables0 %d %d")
        # the levels
        names = [("tables0", "sides0", "sym0", "deg0")]
        for i in range(1, len(self.levels)):
            t, s, y, d = names[-1]
            last = i == len(self.levels) - 1
            new = ("tables" if last else "tables%d" % i, "sides%d" % i,
                   "sym" if last else "sym%d" % i, "deg" if last else "deg%d" % i)
            self.emit("/-- The tiling subdivided %s. -/" % ("once" if i == 1 else "twice"))
            self.emit("def %s : Tables := %s.subdivide %s" % (new[0], t, s))
            self.emit()
            if not last:
                self.emit("/-- The sides of the subdivision. -/")
                self.emit("def %s : SideTables := %s.subdivide %s" % (new[1], s, t))
                self.emit()
            self.emit("/-- The automorphisms of the subdivision. -/")
            self.emit("def %s : SymTables := %s.subdivide" % (new[2], y))
            self.emit()
            self.emit("/-- The number of triangles around a vertex of the subdivision. -/")
            self.emit("def %s : ℕ → ℕ := %s.subDeg %s" % (new[3], t, d))
            self.emit()
            names.append(new)
        if self.L == 1:
            self.emit("/-- The triangulation of the code is the tiling. -/")
            self.emit("def tables : Tables := tables0")
            self.emit()
            self.emit("/-- Its automorphisms. -/")
            self.emit("def sym : SymTables := sym0")
            self.emit()
            self.emit("/-- The number of triangles around a vertex. -/")
            self.emit("def deg : ℕ → ℕ := deg0")
            self.emit()
            names.append(("tables", None, "sym", "deg"))
        self.names = names

    # ------------------------------------------------- symmetry of the colors
    def colorsym(self, c, emit=True):
        """A symmetry of the tiling that fixes the triangle `0` and moves the
        color `c`, if any: a bijection of the triangles carrying the neighbor
        across the side of color `x` to the neighbor across the side of color
        `pi[x]`. Its subdivisions are symmetries of the fine triangulation."""
        lv = self.base
        n, nb = lv.n, lv.nb
        for pi in itertools.permutations(range(3)):
            if pi[c] == c:
                continue
            phi = [None] * n
            phi[0] = 0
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
                pinv = [pi.index(x) for x in range(3)]
                if not emit:
                    return pi
                # it fixes the triangle `0`, so its order is that of `pi`
                order = 2 if pinv == list(pi) else 3
                assert all(phi[phi[q]] == q if order == 2 else phi[phi[phi[q]]] == q for q in range(n))
                self.table("csMapTab", phi, self.wq)
                self.table("csPermTab", list(pi), 2)
                self.table("csPinvTab", pinv, 2)
                self.emit("/-- The symmetry of the tiling, on its triangles. -/")
                self.emit("def csMap (q : ℕ) : ℕ := " + self.look("csMapTab", "q"))
                self.emit()
                self.emit("/-- A symmetry of the tiling that permutes the colors by")
                self.emit("`%s`: it has order %d, which gives its inverse. -/"
                          % (" ".join("%d ↦ %d" % (x, pi[x]) for x in range(3)), order))
                self.emit("def colorsym0 : ColorSymTables where")
                self.emit("  map := csMap")
                self.emit("  inv := %s" % ("csMap" if order == 2 else "fun q => csMap (csMap q)"))
                self.emit("  perm := fun x => " + self.look("csPermTab", "x"))
                self.emit("  pinv := fun x => " + self.look("csPinvTab", "x"))
                self.emit()
                self.emit("/-- The symmetry of the colors on the triangulation of the code. -/")
                self.emit("def colorsym : ColorSymTables := colorsym0%s" % (".subdivide" * (len(self.levels) - 1)))
                self.emit()
                self.segmented("colorsym0", n, "colorsym", "colorsym0.checkIn tables0 %d %d")
                return pi
        return None

    # ------------------------------------ signatures of the tiling, one color
    def hom(self, c):
        """The tree-cotree certificate of the restricted lattice of the color
        `c` of the tiling. Returns the signature of every triangle."""
        lv = self.base
        n, nv, nb, tri = lv.n, lv.nv, lv.nb, lv.tri
        a, b = [x for x in range(3) if x != c]
        darts = [q for q in range(n) if q < nb[q][c]]
        key = lambda q: (tri[q][a], tri[q][b])
        ne = len(darts)
        if self.L == 1:
            # in the order of their ends, which shows that no two are parallel
            darts.sort(key=key)
            assert all(key(darts[i]) < key(darts[i + 1]) for i in range(ne - 1)), "parallel edges"
        num = [0] * n
        for e, q in enumerate(darts):
            num[q] = e
            num[nb[q][c]] = e
        left = [tri[q][a] for q in darts]
        right = [tri[q][b] for q in darts]
        fL = [tri[q][c] for q in darts]
        fR = [tri[nb[q][c]][c] for q in darts]
        adj = [[] for _ in range(nv)]
        for e in range(ne):
            adj[left[e]].append((e, right[e]))
            adj[right[e]].append((e, left[e]))
        # tree: breadth first from the base
        up, depth, seen = [0] * nv, [0] * nv, [False] * nv
        kind, wit = [None] * ne, [0] * ne
        for r in [left[num[0]]] + list(range(nv)):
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
        far = {tri[0][c]: 0}
        dq = deque([tri[0][c]])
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
            if fseen[r] or lv.col[r] != c:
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
        for f in range(nv):
            if lv.col[f] != c:
                continue
            lst, q, x, y = [], lv.lrep[f], a, b
            for _ in range(lv.deg[f]):
                lst.append(q)
                q = nb[q][x]
                x, y = y, x
            assert q == lv.lrep[f] and len(set(lst)) == len(lst), "walk around a vertex"
            s = 0
            for q in lst:
                s ^= sig[num[q]]
            assert s == 0, "signature is not a cocycle"
        t = "h%d" % c
        we = bits(ne - 1)
        if self.L == 1:
            self.table(t + "numTab", num, we)
            self.table(t + "dartTab", darts, self.wq)
            numf = "fun q => " + self.look(t + "numTab", "q")
            dartf = "fun e => " + self.look(t + "dartTab", "e")
        else:
            # the numbering of the sides of the color `c`
            assert all(num[q] == lv.snum[q][c] - c * ne and lv.sdart[c * ne + num[q]] in (q, nb[q][c])
                       for q in range(n))
            numf = "fun q => sideRank %d (Nat.min q (tables0.nb %d q))" % (c, c)
            dartf = "fun e => sides0.dart (Nat.add %d e)" % (c * ne)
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
        self.table(t + "parTab", par)
        self.table(t + "posTab", pos)
        self.table(t + "upTab", up)
        self.table(t + "depthTab", depth)
        self.table(t + "kindTab", kind, 2)
        self.table(t + "witTab", wit)
        self.table(t + "loTab", lo if lo else [0], we)
        self.emit("/-- The signature of an edge of the tiling: the OR of its listed bits. -/")
        self.emit("def %ssig (e : ℕ) : ℕ :=" % t)
        self.emit("  sparseOr (fun p => %s)" % self.look(t + "sigIdx", "p", "      "))
        self.emit("    (Nat.sub (%s)" % self.look(t + "sigOff", "Nat.succ e", "      "))
        self.emit("      (%s))" % self.look(t + "sigOff", "e", "        "))
        self.emit("    (%s) 0" % self.look(t + "sigOff", "e", "      "))
        self.emit()
        self.emit("/-- The restricted lattice of the color %d of the tiling: its %d edges, their" % (c, ne))
        self.emit("signatures (%d bits) and the tree-cotree certificate. -/" % len(lo))
        self.emit("def hom%d : HomTables where" % c)
        self.emit("  c := %d" % c)
        self.emit("  a := %d" % a)
        self.emit("  b := %d" % b)
        self.emit("  ne := %d" % ne)
        self.emit("  num := " + numf)
        self.emit("  dart := " + dartf)
        self.emit("  sig := %ssig" % t)
        self.emit("  deg := deg0")
        self.emit("  par := fun f => " + self.look(t + "parTab", "f"))
        self.emit("  pos := fun f => " + self.look(t + "posTab", "f"))
        self.emit("  up := fun v => " + self.look(t + "upTab", "v"))
        self.emit("  depth := fun v => " + self.look(t + "depthTab", "v"))
        self.emit("  kind := fun e => " + self.look(t + "kindTab", "e"))
        self.emit("  wit := fun e => " + self.look(t + "witTab", "e"))
        self.emit("  loEdge := fun i => " + self.look(t + "loTab", "i"))
        self.emit()
        self.segmented("hom%d_edge" % c, ne, "edge", "hom%d.edgeIn tables0 %%d %%d" % c)
        self.segmented("hom%d_dart" % c, n, "dart", "hom%d.dartIn tables0 %%d %%d" % c)
        self.segmented("hom%d_tree" % c, nv, "tree", "hom%d.treeIn tables0 %%d %%d" % c)
        self.segmented("hom%d_star" % c, nv, "star", "hom%d.starIn tables0 %%d %%d" % c)
        if self.L == 1:
            self.segmented("hom%d_key" % c, ne, "key", "hom%d.keyIn tables0 %%d %%d" % c)
        print("  color %d of the tiling: %d edges, %d signature bits (%d set, at most %d per edge)"
              % (c, ne, len(lo), len(idxs), max(offs[i + 1] - offs[i] for i in range(ne))))
        return [sig[num[q]] for q in range(n)]

    # ------------------------------------------------------------ one color
    def color(self, c, lim, sys_, sig0):
        """The search certificate of the color `c` on the triangulation of the
        code, from the signatures `sig0` of the triangles of the tiling."""
        lv, code = self.fine, self.code
        n, nv, per, nb, tri = lv.n, lv.nv, self.per, lv.nb, lv.tri
        a, b = [x for x in range(3) if x != c]
        dmax = self.dmax
        nlev = len(self.levels) - 1
        # mirror of `Tables.subSig`: an edge of a subdivision carries the
        # signature of the edge of the tiling it lies on, the new edges none
        sig = [0] * n
        for q in range(n):
            p, good = q, True
            for _ in range(nlev):
                if p % 4 != 3 and p % 4 != c:
                    good = False
                    break
                p //= 4
            if good:
                sig[q] = sig0[p]
        for q in range(n):
            assert sig[nb[q][c]] == sig[q]
        for f in range(nv):
            if lv.col[f] == c:
                s = 0
                for q in self.star[f]:
                    s ^= sig[q]
                assert s == 0, "signature is not a cocycle"
        # mirror of `ColorTables.adj`: the walk around a vertex
        adj = [None] * nv
        for v in range(nv):
            if lv.col[v] == c:
                continue
            o = b if lv.col[v] == a else a
            r, row = lv.lrep[v], []
            for _ in range(lv.deg[v] // 2):
                row.append((min(r, nb[r][c]), tri[r][o]))
                r = nb[nb[r][c]][o]
            assert r == lv.lrep[v] and len(row) <= dmax
            adj[v] = row
        left = [t[a] for t in tri]
        right = [t[b] for t in tri]
        fL = [t[c] for t in tri]
        fR = [tri[nb[q][c]][c] for q in range(n)]
        # Symmetry breaking: the type of a triangle is its number modulo `per`
        # (the automorphisms preserve it), the type of an edge the smaller
        # type of its two darts. A cycle is moved so that a dart of least type
        # lies in the base, so the search from the base dart `q0` only crosses
        # edges of type at least `q0`, and is not needed at all when the other
        # dart of its edge has a smaller type.
        etab = [min(q % per, nb[q][c] % per) for q in range(n)]
        need = [q0 for q0 in range(per) if q0 <= nb[q0][c] % per]
        # the searches from the same vertex share their potentials, which are
        # those of the least type among them
        group, ctype, sclass, srcs = {}, [], [0] * per, []
        for q0 in need:
            s = left[min(q0, nb[q0][c])]
            key = 0 if SHARE == 2 else s if SHARE else q0
            if key not in group:
                group[key] = len(ctype)
                ctype.append(q0)
                srcs.append([])
            sclass[q0] = group[key]
            if s not in srcs[group[key]]:
                srcs[group[key]].append(s)
        ns = len(ctype)
        # Potentials, stored on the ball of radius `rad` around the base, with
        # the value `cap` (and the reference signature zero) outside it: a
        # closed walk of length at most `lim` stays within lim / 2 of its
        # start, and with `rad = lim / 2` the search is cut exactly where the
        # potentials of the whole lattice would cut it. The reference
        # signatures follow a shortest-path tree.
        rad = max(1, lim // 2 + RADIUS)
        cap = rad + 1
        big = lim + 2
        dists, fulls = [], []
        for t0, src in zip(ctype, srcs):
            dist, full = {s: 0 for s in src}, {s: 0 for s in src}
            dq = deque(src)
            while dq:
                u = dq.popleft()
                if dist[u] == rad:
                    continue
                for e, v in adj[u]:
                    if etab[e] >= t0 and v not in dist:
                        dist[v] = dist[u] + 1
                        full[v] = full[u] ^ sig[e]
                        dq.append(v)
            dists.append(dist)
            fulls.append(full)
        ball = sorted(set().union(*dists))
        nball = len(ball)
        slot = [0] * nv
        for i, u in enumerate(ball):
            slot[u] = i + 1
        d0s, d1s, pres = [], [], []
        for t0, dist, full in zip(ctype, dists, fulls):
            d0, d1, pre = [cap] * nv, [cap] * nv, [0] * nv
            for u, d in dist.items():
                d0[u], pre[u] = d, full[u]
            heap = []
            for u in ball:
                best = big
                for e, v in adj[u]:
                    if etab[e] < t0:
                        continue
                    if not slot[v]:
                        best = min(best, cap + 1)
                    elif pre[u] ^ sig[e] != pre[v]:
                        best = min(best, d0[v] + 1)
                d1[u] = best
                heapq.heappush(heap, (best, u))
            while heap:
                d, u = heapq.heappop(heap)
                if d > d1[u]:
                    continue
                for e, v in adj[u]:
                    if etab[e] >= t0 and slot[v] and pre[u] ^ sig[e] == pre[v] and d + 1 < d1[v]:
                        d1[v] = d + 1
                        heapq.heappush(heap, (d + 1, v))
            d0s.append(d0)
            d1s.append(d1)
            pres.append(pre)
        K = dict(c=c, a=a, b=b, sig=sig, adj=adj, lim=lim, sys=sys_, d0=d0s, d1=d1s, pre=pres,
                 left=left, right=right, fL=fL, fR=fR, dmax=dmax, sclass=sclass, etab=etab,
                 need=need, ball=ball, ctype=ctype)
        stats = self.simulate(K)
        # ---- Lean
        t = "c%d" % c
        self.rank_table(t + "slotTab", [ball], nv)
        self.table(t + "ballTab", ball, bits(nv - 1))
        self.table(t + "sclassTab", sclass)
        wd = bits(big)
        self.table(t + "d0Tab", [d0s[j][u] for j in range(ns) for u in ball], wd)
        self.table(t + "d1Tab", [d1s[j][u] for j in range(ns) for u in ball], wd)
        # the reference signatures: the distinct ones, as lists of set bits
        ids, vals, pid = {0: 0}, [0], []
        for j in range(ns):
            for u in ball:
                x = pres[j][u]
                if x not in ids:
                    ids[x] = len(vals)
                    vals.append(x)
                pid.append(ids[x])
        poffs, pidxs = [0], []
        for x in vals:
            i = 0
            while x:
                if x & 1:
                    pidxs.append(i)
                x >>= 1
                i += 1
            poffs.append(len(pidxs))
        self.table(t + "preId", pid)
        self.table(t + "preOff", poffs)
        self.table(t + "preIdx", pidxs if pidxs else [0])
        self.emit("/-- A reference signature: the OR of its listed bits. -/")
        self.emit("def %spre (i : ℕ) : ℕ :=" % t)
        self.emit("  sparseOr (fun p => %s)" % self.look(t + "preIdx", "p", "      "))
        self.emit("    (Nat.sub (%s)" % self.look(t + "preOff", "Nat.succ i", "      "))
        self.emit("      (%s))" % self.look(t + "preOff", "i", "        "))
        self.emit("    (%s) 0" % self.look(t + "preOff", "i", "      "))
        self.emit()
        sg = "hom%d.dsig" % c
        for _ in range(nlev):
            sg = "Tables.subSig %d (%s)" % (c, sg) if " " in sg else "Tables.subSig %d %s" % (c, sg)
        self.emit("/-- The certificate for the color %d: the %d families of potentials of the" % (c, ns))
        self.emit("searches, on the %d vertices within %d steps of the base. -/" % (nball, rad))
        self.emit("def color%d : ColorTables where" % c)
        self.emit("  c := %d" % c)
        self.emit("  a := %d" % a)
        self.emit("  b := %d" % b)
        self.emit("  sig := %s" % sg)
        self.emit("  deg := deg")
        self.emit("  dmax := %d" % dmax)
        self.emit("  lim := %d" % lim)
        self.emit("  sys := %d" % sys_)
        self.emit("  per := %d" % per)
        self.emit("  sclass := fun q0 => " + self.look(t + "sclassTab", "q0"))
        self.emit("  slot := fun u => rankSlot (%s) (Nat.mod u 32)" % self.look(t + "slotTab", "Nat.div u 32"))
        self.emit("  nball := %d" % nball)
        self.emit("  ball := fun i => " + self.look(t + "ballTab", "i"))
        self.emit("  cap := %d" % cap)
        idx = "Nat.add (Nat.mul %d j) i" % nball
        self.emit("  d0t := fun j i => " + self.look(t + "d0Tab", idx))
        self.emit("  d1t := fun j i => " + self.look(t + "d1Tab", idx))
        self.emit("  pret := fun j i => %spre (%s)" % (t, self.look(t + "preId", idx)))
        self.emit()
        self.segmented("color%d_slot" % c, nv, "slot", "color%d.slotIn %%d %%d" % c)
        self.wide[c] = lim >= sys_ + 3
        self.rest[c] = lim >= sys_ + 5
        if self.rest[c]:
            # the nested cuts of this regime walk around `CUT_UNIT` vertices per unit
            RATE["cut"] = REST_CUT_RATE
        R = "Rest" if self.rest[c] else ""
        if self.wide[c]:
            self.segmented("color%d_square" % c, nv, "square", "color%d.squareIn tables %%d %%d" % c)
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
                        est))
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
                haves = []
                for gi, (_, ks) in enumerate(bins):
                    gn = "%s_g%d" % (nm, gi)
                    tot = [sum(k[j] for k in ks) for j in (2, 3, 4)]
                    est = search_seconds(*tot) + THEOREM_SECONDS
                    self.checks.append((
                        "-- %d nodes, %d closed walks, %d cuts\ntheorem %s :\n%s\n  decide +kernel"
                        % (tot[0], tot[1], tot[2], gn,
                           search_stmt("color%d.searchSubs%s" % (c, R), q0, t[1],
                                       [k[1][-1] for k in ks], " = true := by")), est))
                    # the children of a group, by their index
                    lemma = "        color%d.searchSub%s_of_searchSubs%s tables" % (c, R, R)
                    arg = " %s (i := i) hi\n" % gn
                    if len(lemma) + len(arg) > 100:
                        arg = "\n         " + arg
                    haves.append("      have g%d := fun i hi =>\n%s%s" % (gi, lemma, arg))
                    for k in ks:
                        names[k[1][-1]] = "g%d %d (by decide)" % (gi, k[1][-1])
                names = [names[i] for i in range(len(t[2]))]
                lines, cur = [], "      exacts ["
                for i, x in enumerate(names):
                    piece = x + ("," if i + 1 < len(names) else "]")
                    if len(cur) + len(piece) + 1 > 98:
                        lines.append(cur.rstrip())
                        cur = "        "
                    cur += piece + " "
                lines.append(cur.rstrip())
                body = ("color%d.searchSub%s_of_children tables fun i hi => by\n"
                        "      have hi' : i < %d := hi\n%s"
                        "      interval_cases i\n%s" % (c, R, dmax, "".join(haves), "\n".join(lines)))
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
                                    % (c, q0, c, R, q0), est))
            else:
                walk(tree)
            if self.rest[c]:
                sn = K["short"][q0]
                est = sn[0] * RATE["node"] + sn[2] * BALL_SECONDS + THEOREM_SECONDS
                self.checks.append(("-- %d nodes, %d closed walks, %d balls\n" % sn +
                                    "theorem color%d_short_%d : color%d.shortCheck tables %d = true := by\n  decide +kernel"
                                    % (c, q0, c, q0), est))
        self.asm[c] = "\n".join(asm) + ("\n" if asm else "")
        for j, t0 in enumerate(ctype):
            self.segmented("color%d_near_%d" % (c, j), nball, "near",
                           "color%d.nearIn tables %d %d %%d %%d" % (c, j, t0))
        self.need[c] = need
        self.sclass[c] = sclass
        self.ctype[c] = ctype
        self.sys[c] = sys_
        print("  color %d: lim=%d sys=%d dmax=%d; ball %d vertices, %d reference"
              " signatures (%d bits); dfs nodes %d, closed walks %d, cuts %d"
              % (c, lim, sys_, dmax, nball, len(vals), len(pidxs), sum(x[0] for x in stats),
                 sum(x[1] for x in stats), sum(x[2] for x in stats)))
        print("    per start (nodes/closed):", " ".join("%d/%d" % st[:2] for st in stats if st[0]))
        if self.rest[c]:
            print("    short searches (nodes, closed, balls):",
                  " ".join("%d/%d/%d" % K["short"][q0] for q0 in need))

    # --------------------------------------- mirror of the Lean-side search
    def simulate(self, K):
        nv, per, nb = self.nv, self.per, self.fine.nb
        left, right, sig, adj = K["left"], K["right"], K["sig"], K["adj"]
        lim, sys_ = K["lim"], K["sys"]
        rest = lim >= sys_ + 5
        assert sys_ <= lim + 1 and lim < sys_ + (12 if rest else 5), (lim, sys_)
        if lim >= sys_ + 3:
            # mirror of `SquareOK`: no vertex is reached twice in two steps
            for u in range(nv):
                if self.fine.col[u] == K["a"]:
                    two = [w for e, v in adj[u] for e2, w in adj[v] if e2 != e]
                    assert len(set(two)) == len(two), "cycle of length four"
        stats, plans, shorts = [], [], {}
        etab, need = K["etab"], K["need"]
        # mirror of `NearOK` at the vertices of the ball
        for t0, d0, d1, pre in zip(K["ctype"], K["d0"], K["d1"], K["pre"]):
            for x in K["ball"]:
                for e, y in adj[x]:
                    if etab[e] < t0:
                        continue
                    for u, v in ((x, y), (y, x)):
                        assert d0[u] <= d0[v] + 1, "distance potential"
                        assert d1[u] <= (d1[v] if pre[u] ^ sig[e] == pre[v] else d0[v]) + 1, "second potential"
        for q0 in range(per):
            if q0 not in need:
                stats.append((0, 0, 0))
                plans.append(None)
                continue
            j = K["sclass"][q0]
            d0, d1, pre = K["d0"][j], K["d1"][j], K["pre"][j]
            e0 = min(q0, nb[q0][K["c"]])
            s, v0 = left[e0], right[e0]
            assert pre[s] == 0 and d0[s] == 0
            # mirror of the filter in `ColorTables.searchData`
            fadj = [row and [(e, u) for e, u in row if etab[e] >= q0] for row in adj]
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
                                g = self.fine.tri[self.fine.nb[q][K["c"]]][K["c"]]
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
        tri, nb = self.fine.tri, self.fine.nb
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
        tri, nb = self.fine.tri, self.fine.nb
        e0 = min(q0, nb[q0][c])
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
    quoted = sys.argv[5] if len(sys.argv) > 5 else ""
    g = Gen(spec, L, name)
    code = g.code
    dres, dstr, sres, sshr = code.bounds()
    lim = dstr - 2
    print("%s L=%d: n=%d nv=%d b1=%d per=%d (tiling: %d triangles, %d vertices) dres=%d dstring=%d"
          " R-systoles %s" % (spec, L, code.n, code.nv, code.b1, code.per, g.base.n, g.base.nv,
                              dres, dstr, sres))
    # the colors with the longest restricted systoles are the cheapest
    order = sorted(range(3), key=lambda c: (-sres[c], c))
    # with a symmetry of the tiling that moves a color, its certificate is enough
    pi = None
    if not os.environ.get("HYPCOLOR_TWO"):
        for c in order:
            pi = g.colorsym(c, emit=False)
            if pi is not None:
                order = [c] + [x for x in order if x != c]
                break
    os.makedirs(outdir, exist_ok=True)
    for fn in os.listdir(outdir):
        if fn.endswith(".lean"):
            os.remove(os.path.join(outdir, fn))
    mod = "QEC.Stabilizer.Codes.HyperbolicColor.%s." % name
    lib = "QEC.Stabilizer.Framework.ColorSurface.Certificate."
    rest = lim >= min(sres[order[0]], lim + 1) + 5
    total = 0
    g.header("Tables of the color code `%s`, side length %d" % (spec, L),
             "The tiling\n(%d triangles, %d vertices), its symmetries, the signatures of its edges, the\n"
             "potentials of the cycle searches and the witnesses of the distance %d."
             % (g.base.n, g.base.nv, dstr),
             [lib + "Instance", lib + "Level"] + ([lib + "ColorTablesRestSound"] if rest else []))
    g.tiling_tables()
    if pi is not None:
        g.colorsym(order[0])
    colors = order[:1] if pi is not None else order[:2]
    for c in colors:
        # a systole beyond `lim + 1` is not needed: there is no cycle to settle
        g.color(c, lim, min(sres[c], lim + 1), g.hom(c))
    g.witness(dstr)
    total += g.write(outdir, "Data.lean")
    # pack the checks into files of bounded estimated time
    files, cur, cur_t = [], [], 0.0
    for text, est in g.checks:
        if cur and cur_t + est > FILE_SECONDS:
            files.append((cur, cur_t))
            cur, cur_t = [], 0.0
        cur.append(text)
        cur_t += est
    files.append((cur, cur_t))
    for i, (texts, est) in enumerate(files):
        g.header("Kernel checks %d of the color code `%s`, side length %d" % (i + 1, spec, L),
                 "Each theorem is one\nrange of a check; see `Code` for what they establish. Estimated time %d s." % est,
                 [mod + "Data"])
        for t in texts:
            g.emit(t)
            g.emit()
        total += g.write(outdir, "Check%02d.lean" % (i + 1))
    # assembly
    c1 = colors[0]
    nlev = len(g.levels) - 1
    P = dict(name=name, spec=spec, L=L, n=code.n, nv=code.nv, d=dstr, lim=lim, c1=c1,
             quoted=quoted, k=g.k, M=g.M, n0=g.base.n, nv0=g.base.nv)
    P["imports"] = "\n".join("public import %sCheck%02d" % (mod, i + 1) for i in range(len(files)))
    J = lambda key, ok: g.joined(key, ok)
    P["tables0"] = J("tables0", "tables0.ok_of_checkIn")
    P["sym0"] = J("sym0", "sym0.ok_of_checkIn tables0")
    P["vertex0"] = J("vertex0", "Tables.ok_of_vertexIn (D := tables0)").replace("\n", "\n  ")
    P["deg0"] = J("deg0", "Tables.ok_of_degIn").replace("\n", "\n  ")
    P["conn0"] = J("conn0", "Tables.ok_of_connIn (D := tables0)").replace("\n", "\n    ")
    P["digon0"] = J("digon0", "Tables.ok_of_digonIn (D := tables0)").replace("\n", "\n    ")
    levels = ""
    if L > 1:
        levels += ("theorem sides0_valid : sides0.Valid tables0 :=\n  ⟨%s,\n    %s⟩\n\n"
                   % (J("sides0", "SideTables.ok_of_checkIn (D := tables0) (S := sides0)").replace("\n", "\n  "),
                      J("sides0s", "SideTables.ok_of_sideIn (D := tables0) (S := sides0)").replace("\n", "\n  ")))
    for i in range(1, nlev + 1):
        t, s, y, d = g.names[i - 1]
        t2, s2, y2, d2 = g.names[i]
        if i > 1:
            ps = g.names[i - 2][1]
            pt = g.names[i - 2][0]
            levels += ("theorem %s_valid : %s.Valid %s :=\n  SideTables.subdivide_valid %s_valid\n\n"
                       % (s, s, t, ps))
        levels += ("/-- What the certificates use of the tiling subdivided %s. -/\n"
                   "theorem good%s : %s.Good %s %s %d :=\n  good%s.subdivide %s_valid\n\n"
                   % ("once" if i == 1 else "twice", "" if i == nlev else str(i), t2, y2, d2, g.M,
                      i - 1, s))
    if L == 1:
        levels += "theorem good : tables.Good sym deg %d := good0\n\n" % g.M
    P["levels"] = levels
    prev = "good%d" % (nlev - 1) if nlev else None           # the level below the finest
    sprev = g.names[nlev - 1][1] if nlev else None
    tprev = g.names[nlev - 1][0] if nlev else None
    P["searchdoc"] = ("  search over the simple nontrivial cycles of the restricted lattice of length\n"
                      "  at most `%d` through a base edge, each settled by its odd components or by\n"
                      "  nested odd cuts;" % lim)
    if rest:
        assert pi is not None, "two searches: only with a symmetry of the colors"
        P["searchdoc"] = (
            "  two searches through a base edge of the restricted lattice: over the simple\n"
            "  nontrivial cycles of length at most `%d`, each settled by its odd components\n"
            "  or by nested cuts, and over all the cycles of length at most `%d`, each\n"
            "  shown to lie in a small ball. The restriction of a chain of weight at most\n"
            "  `%d` consists of one of the former and at most one of the latter, and the\n"
            "  bounds allow for it;" % (lim, lim - g.sys[c1], lim))
    tail = ("\n    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide)\n"
            "    (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)")
    if pi is None:
        c2 = colors[1]
        P["colordoc"] = ("* `color%d_valid`, `color%d_valid`: for the colors `%d` and `%d`, the"
                         % (c1, c2, c1, c2))
        P["extra"] = ""
        P["distance"] = ("Tables.hasCodeDistance (X := witnessX) (Z := witnessZ) good.valid good.sym\n"
                         "    color%d_valid color%d_valid (by decide) (by decide) (by decide) (by decide)"
                         % (c1, c2)) + tail
    else:
        P["colordoc"] = ("* `colorsym_valid`: a symmetry of the triangulation that moves the color `%d`\n"
                         "  to the color `%d`, so that one color certificate is enough;\n"
                         "* `color%d_valid`: for the color `%d`, the" % (c1, pi[c1], c1, c1))
        sub = "colorsym0_valid"
        for i in range(nlev):
            sub = "ColorSymTables.subdivide_valid (S := %s) %s" % (g.names[i][1], "(%s)" % sub if " " in sub else sub)
        P["extra"] = ("theorem colorsym0_valid : colorsym0.Valid tables0 :=\n"
                      "  ⟨by decide +kernel,\n    %s⟩\n\n"
                      "theorem colorsym_valid : colorsym.Valid tables :=\n  %s\n\n"
                      % (J("colorsym0", "colorsym0.ok_of_checkIn tables0").replace("\n", "\n  "),
                         sub.replace(" (ColorSymTables", "\n    (ColorSymTables")))
        P["distance"] = ("Tables.hasCodeDistance_of_colorSym%s (X := witnessX) (Z := witnessZ) good.valid\n"
                         "    good.sym color%d_valid colorsym_valid (by decide +kernel) (by decide) (by decide)"
                         % ("_rest" if g.rest[c1] else "", c1)) + tail
    blocks = []
    for c in colors:
        Q = dict(c=c, per=code.per)
        for part in ("edge", "dart", "tree", "star"):
            Q[part] = J("hom%d_%s" % (c, part), "HomTables.ok_of_%sIn (D := tables0) (H := hom%d)" % (part, c)
                        ).replace("\n", "\n  ")
        det = "HomTables.detects tables0_valid hom%d_valid" % c
        sg = "hom%d.dsig" % c
        for i in range(1, nlev + 1):
            det = ("Tables.detects_subdivide (c := ⟨%d, by decide⟩) (ω := %s)\n%sgood%d.valid %s_valid good%s.valid\n%s(%s)"
                   % (c, sg, "      " + "  " * (nlev - i), i - 1, g.names[i - 1][1], "" if i == nlev else str(i),
                      "      " + "  " * (nlev - i), det))
            psg = sg
            sg = "Tables.subSig %d %s" % (c, "(%s)" % sg if " " in sg else sg)
        Q["detects"] = det
        if L == 1:
            Q["nopar"] = ("HomTables.noPar tables0_valid hom%d_valid\n      (%s)"
                          % (c, J("hom%d_key" % c, "HomTables.ok_of_keyIn (D := tables0) (H := hom%d)" % c
                                     ).replace("\n", "\n    ")))
            Q["signb"] = "fun _ hq => HomTables.dsig_nb hom%d_valid hq" % c
        else:
            Q["nopar"] = ("Tables.noPar_subdivide %s.valid %s_valid good.valid\n      (%s.digon ⟨%d, by decide⟩)"
                          % (prev, sprev, prev, c))
            Q["signb"] = ("fun q _ =>\n    Tables.subSig_nb %s %s (c := %d) (by decide) %s q"
                          % (tprev, sprev, c, "(%s)" % psg if " " in psg else psg))
        Q["slot"] = J("color%d_slot" % c, "ColorTables.ok_of_slotIn (K := color%d)" % c).replace("\n", "\n  ")
        Q["hlim"] = "Or.inl (by decide)"
        Q["square"] = g.asm[c]
        if g.wide[c]:
            Q["hlim"] = "Or.inr ⟨by decide, color%d_square⟩" % c
            Q["square"] += ("theorem color%d_square : ∀ u < tables.nv, color%d.SquareOK tables u :=\n  %s\n\n"
                            % (c, c, J("color%d_square" % c,
                                       "ColorTables.ok_of_squareIn (D := tables) (K := color%d)" % c)))
        Q["cases"] = "\n".join(
            (("  · exact fun _ => color%d.startRestOK_of_searchCheck tables (by decide +kernel)\n"
              "      (by decide +kernel) color%d_search_%d color%d_short_%d color%d_near_%d"
              % (c, c, q0, c, q0, c, g.sclass[c][q0])) if g.rest[c] else
             ("  · exact fun _ => color%d.startOK_of_searchCheck tables (by decide +kernel)\n"
              "      (by decide +kernel) color%d_search_%d color%d_near_%d"
              % (c, c, q0, c, g.sclass[c][q0]))) if q0 in g.need[c] else
            "  · exact fun h => absurd h (by decide +kernel)"
            for q0 in range(code.per))
        Q["nears"] = "\n".join(NEAR_BLOCK % dict(c=c, j=j, t=t0, proof=J(
            "color%d_near_%d" % (c, j), "ColorTables.ok_of_nearIn (D := tables) (K := color%d)" % c))
            for j, t0 in enumerate(g.ctype[c]))
        blocks.append((COLOR_BLOCK_REST if g.rest[c] else COLOR_BLOCK) % Q)
    P["blocks"] = "\n".join(blocks)
    with open(os.path.join(outdir, "Code.lean"), "w") as f:
        f.write(CODE_TEMPLATE % P)
    total += len((CODE_TEMPLATE % P).encode())
    est_total = sum(e for _, e in g.checks)
    print("wrote %s: %d check files, %.2f MB, estimated %d s of kernel checks (largest file %d s), k = %d"
          % (outdir, len(files), total / 1e6, est_total, max(e for _, e in files), g.k))


NEAR_BLOCK = """theorem color%(c)d_near_%(j)d :
    ∀ i < color%(c)d.nball, color%(c)d.NearOK tables %(j)d %(t)d (color%(c)d.ball i) :=
  %(proof)s
"""

COLOR_BLOCK = """theorem hom%(c)d_valid : hom%(c)d.Valid tables0 where
  hc := by decide
  ha := by decide
  hb := by decide
  hac := by decide
  hbc := by decide
  hab := by decide
  edge := %(edge)s
  dart := %(dart)s
  tree := %(tree)s
  star := %(star)s

theorem color%(c)d_graph : color%(c)d.Graph tables :=
  good.graph (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)

%(square)s%(nears)s
theorem color%(c)d_start : ∀ q0 < sym.per,
    q0 %% color%(c)d.per ≤ tables.nb color%(c)d.c q0 %% color%(c)d.per →
      color%(c)d.StartOK tables q0 := by
  intro q0 hq0
  change q0 < %(per)d at hq0
  interval_cases q0
%(cases)s

theorem color%(c)d_valid : color%(c)d.Valid good.valid sym.per where
  graph := color%(c)d_graph
  hper := by decide
  hsys := by decide
  hlim := %(hlim)s
  nopar := %(nopar)s
  detects := %(detects)s
  sig_nb := %(signb)s
  slot := %(slot)s
  start := color%(c)d_start
"""

assert "color%(c)d.StartOK tables q0" in COLOR_BLOCK and "  hlim := %(hlim)s\n" in COLOR_BLOCK
COLOR_BLOCK_REST = COLOR_BLOCK.replace(
    "color%(c)d.StartOK tables q0", "color%(c)d.StartRestOK tables q0").replace(
    "color%(c)d.Valid good.valid sym.per", "color%(c)d.ValidRest good.valid sym.per").replace(
    "  hlim := %(hlim)s\n", "  hlim := by decide\n  square := color%(c)d_square\n")

CODE_TEMPLATE = """module

%(imports)s

/-!
# The semi-hyperbolic color code `%(spec)s`, side length %(L)d: `[[%(n)d, %(k)d, %(d)d]]`

Generated by `scripts/hypcolor/gen.py`; do not edit. The color code of the
tiling `%(spec)s` of arXiv:2610.03682 with side length %(L)d, on %(n)d qubits.
%(quoted)s

`stabilizerCodeWithDistance` gives its parameters `[[%(n)d, %(k)d, %(d)d]]`.
Everything is checked by the kernel from the tables of `Data`, in the theorems
of the `Check` files:

* `good0`: the tables describe the tiling (%(n0)d triangles), a connected colored
  triangulation in which no two triangles share two sides, with three
  automorphisms that move every triangle to the triangle `0`. The
  triangulation of the code is the tiling with every triangle cut into
  `%(L)d * %(L)d`, computed from these tables, and inherits all of it (`good`),
  which gives the number of logical qubits;
%(colordoc)s
  tree-cotree certificate of the tiling, which gives signatures that detect
  the homology of the restricted lattice of the code, and the
%(searchdoc)s
* `witnessX`, `witnessZ`: a zero-syndrome chain of weight `%(d)d` and a
  zero-syndrome chain meeting it in an odd number of qubits.
-/

@[expose] public section

namespace Quantum.Stabilizer.HyperbolicColor.%(name)s

open ColorSurface StabilizerGroup

theorem tables0_valid : tables0.Valid :=
  %(tables0)s

theorem sym0_valid : sym0.Valid tables0 :=
  %(sym0)s

/-- What the certificates use of the tiling. -/
theorem good0 : tables0.Good sym0 deg0 %(M)d where
  valid := tables0_valid
  sym := sym0_valid
  pos := by decide
  vertex := %(vertex0)s
  hdeg := %(deg0)s
  hm := by decide
  conn := Tables.gemConnected_of_rank tables0_valid
    (%(conn0)s)
    (by decide)
  digon := Tables.noDigon_of_digonOK tables0_valid
    (%(digon0)s)

%(levels)s%(extra)s%(blocks)s
/-- The colored triangulation: %(n)d triangles, %(nv)d vertices. -/
noncomputable def triangulation : ColorTriangulation := Tables.toTriangulation good.valid

/-- The checks have rank `%(nv)d - 2`: the code has `%(k)d` logical qubits. -/
theorem finrank_H1 : Module.finrank (ZMod 2) triangulation.homologicalCode.H1 = %(k)d :=
  good.finrank_H1.trans (by decide +kernel)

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
    import signal
    signal.alarm(int(os.environ.get("HYPCOLOR_ALARM", "280")))
    main()
