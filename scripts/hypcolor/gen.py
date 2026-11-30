"""Generate the kernel-checked certificate of a semi-hyperbolic color code.

    python3 scripts/hypcolor/gen.py SPEC L NAME OUT.lean [c1,c2]

SPEC and L are a tiling spec and a side length as in tools/hypdist/codes.txt,
NAME is the Lean namespace, and c1,c2 are the two colors whose restrictions
are searched (default 0,1). The construction of the tiling is imported from
tools/hypdist (HYPDIST environment variable; default: the untracked directory
of the main checkout). Nothing computed here is trusted: every table written
to the Lean file is re-checked by the kernel. `simulate` mirrors the Lean
checks so that a bad certificate is caught here rather than by a slow build.
"""
import heapq
import os
import sys
from collections import deque

HYPDIST = os.environ.get("HYPDIST", "/Users/stavanjain/Code/QECLean/tools/hypdist")
sys.path.insert(0, HYPDIST)
from hyp import Code  # noqa: E402
from tilings import tiling  # noqa: E402
from witness import string_logical, left_action, syndrome_zero  # noqa: E402


def bits(m):
    return max(1, int(m).bit_length())


def pack(values, width):
    x = 0
    for i, v in enumerate(values):
        assert 0 <= v < (1 << width), (v, width)
        x |= v << (width * i)
    return x


class Gen:
    def __init__(self, spec, L):
        self.spec, self.L = spec, L
        self.code = code = Code(tiling(spec), L)
        self.n, self.nv, self.per = code.n, code.nv, code.per
        self.out = []
        self.tabs = {}

    # ---------------------------------------------------------- Lean output
    def emit(self, s=""):
        for line in s.split("\n"):
            self.out.append(line.rstrip())

    LEAF_BITS = 4096

    def table(self, name, values, width=None):
        """Emit a table as a function from block index to a block of entries.

        The entries are packed into blocks of at most LEAF_BITS bits, one
        definition per block, reached through a binary tree of definitions.
        A lookup then only ever shifts one block: the kernel caches every
        intermediate number, so shifting a whole table per lookup costs
        (number of lookups) x (table size) of memory.
        """
        width = width or bits(max(values) if values else 0)
        m = max(1, self.LEAF_BITS // width)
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
            self.emit("def %s (k : ℕ) : ℕ := bif Nat.blt k %d then %s else %s" % (nm, mid, left, right))
            self.emit()
            return nm + " k"
        build(0, len(blocks), top=True)
        return width

    def look(self, name, index):
        width, m = self.tabs[name]
        mask = str((1 << width) - 1) if width <= 32 else "(Nat.sub (Nat.pow 2 %d) 1)" % width
        return ("\n    Nat.land (Nat.shiftRight (%s (Nat.div (%s) %d))\n      (Nat.mul %d (Nat.mod (%s) %d)))\n      %s"
                % (name, index, m, width, index, m, mask))

    # ------------------------------------------- triangulation and symmetry
    def base(self):
        code, n, nv = self.code, self.n, self.nv
        wq, wv = bits(n - 1), bits(nv - 1)
        self.wq, self.wv = wq, wv
        self.table("nbTab", [code.nb[q][c] for q in range(n) for c in range(3)], wq)
        self.table("vtxTab", [code.tri[q][c] for q in range(n) for c in range(3)], wv)
        self.table("colTab", code.vcol, 2)
        rep = [None] * nv
        for q in range(n):
            for c in range(3):
                if rep[code.tri[q][c]] is None:
                    rep[code.tri[q][c]] = q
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
            for q, d in dist.items():
                lrank[q][c] = d
        wr = self.table("lrankTab", [lrank[q][c] for q in range(n) for c in range(3)])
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
        self.aut = [[auts[x][q // per] * per + q % per for q in range(n)] for x in range(3)]
        self.arank = [wl[q // per] for q in range(n)]
        for q in range(n):
            assert q < per or any(self.arank[self.aut[x][q]] < self.arank[q] for x in range(3))
            for x in range(3):
                assert self.aut[x][self.aut[x][q]] == q
                for c in range(3):
                    assert self.aut[x][code.nb[q][c]] == code.nb[self.aut[x][q]][c]
        self.table("autTab", [self.aut[x][q] for q in range(n) for x in range(3)], self.wq)
        wa = self.table("arankTab", self.arank)
        self.emit("/-- Three automorphisms and the orbit certificate. -/")
        self.emit("def sym : SymTables where")
        self.emit("  aut := fun g q => " + self.look("autTab", "Nat.add (Nat.mul 3 q) g"))
        self.emit("  per := %d" % per)
        self.emit("  arank := fun q => " + self.look("arankTab", "q"))
        self.emit()

    # ------------------------------------------------------ rank certificate
    def rank(self):
        """A peeling order on the vertices: all but two are numbered, each with
        a triangle whose other two vertices are unnumbered or numbered earlier."""
        code, n, nv = self.code, self.n, self.nv
        star = [[] for _ in range(nv)]
        for q in range(n):
            for c in range(3):
                star[code.tri[q][c]].append(q)
        z1, z2 = code.tri[0][0], code.tri[0][1]
        pos, piv, inv = [0] * nv, [0] * nv, [0] * nv
        done = [False] * nv
        cnt = [0] * n
        nxt = 1
        todo = deque()

        def resolve(f):
            done[f] = True
            for q in star[f]:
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
        self.emit("theorem rank_check : rank.check tables = true := by decide +kernel")
        self.emit()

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
        # tree
        up, depth, seen = [0] * nv, [0] * nv, [False] * nv
        kind, wit = [None] * ne, [0] * ne
        for r in range(nv):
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
        # cotree
        fadj = [[] for _ in range(nv)]
        fedges = [[] for _ in range(nv)]
        for e in range(ne):
            if fL[e] != fR[e]:
                fedges[fL[e]].append(e)
                fedges[fR[e]].append(e)
                if kind[e] is None:
                    fadj[fL[e]].append((e, fR[e]))
                    fadj[fR[e]].append((e, fL[e]))
        par, pos, fseen, order = [0] * nv, [0] * nv, [False] * nv, []
        for r in range(nv):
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
        for f in reversed(order):
            e0 = par[f] - 1
            s = 0
            for e in fedges[f]:
                if e != e0:
                    s ^= sig[e]
            sig[e0] = s
        for f in range(nv):
            s = 0
            for e in fedges[f]:
                s ^= sig[e]
            assert s == 0, "signature is not a cocycle"
        # potentials
        cap = lim + 2
        d0s, d1s, pres = [], [], []
        for q0 in range(per):
            s = left[num[q0]]
            # reference signatures: along a shortest-path tree from the start
            # vertex, so that the second potential prunes as much as possible
            d0, pre = [None] * nv, [0] * nv
            d0[s] = 0
            dq = deque([s])
            while dq:
                u = dq.popleft()
                for e, v in adj[u]:
                    if d0[v] is None:
                        d0[v], pre[v] = d0[u] + 1, pre[u] ^ sig[e]
                        dq.append(v)
            INF = 10 ** 9
            d1 = [INF] * nv
            heap = []
            for e in range(ne):
                u, v = left[e], right[e]
                if d0[u] is None:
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
                    if pre[u] ^ sig[e] == pre[v] and d + 1 < d1[v]:
                        d1[v] = d + 1
                        heapq.heappush(heap, (d + 1, v))
            d0s.append([cap if x is None else min(x, cap) for x in d0])
            d1s.append([min(x, cap) for x in d1])
            pres.append(pre)
        K = dict(c=c, a=a, b=b, ne=ne, num=num, dart=darts, sig=sig, w=w, par=par, pos=pos, up=up,
                 depth=depth, kind=kind, wit=wit, lo=lo, adj=adj, lim=lim, sys=sys_, d0=d0s, d1=d1s,
                 pre=pres, left=left, right=right, fL=fL, fR=fR, dmax=dmax)
        self.simulate(K)
        # Lean
        t = "c%d" % c
        we = bits(ne - 1)
        wnum = self.table(t + "numTab", num, we)
        self.table(t + "dartTab", darts, self.wq)
        self.table(t + "sigTab", sig, w)
        wpar = self.table(t + "parTab", par)
        wpos = self.table(t + "posTab", pos)
        wup = self.table(t + "upTab", up)
        wdep = self.table(t + "depthTab", depth)
        self.table(t + "kindTab", kind, 2)
        wwit = self.table(t + "witTab", wit)
        self.table(t + "loTab", lo if lo else [0], we)
        rec = 1 + we + self.wv
        recs = []
        for v in range(nv):
            for i in range(dmax):
                if i < len(adj[v]):
                    e, u = adj[v][i]
                    recs.append(1 | (e << 1) | (u << (1 + we)))
                else:
                    recs.append(0)
        rows = [pack(recs[v * dmax:(v + 1) * dmax], rec) for v in range(nv)]
        self.table(t + "adjTab", rows, dmax * rec)
        wd = bits(cap)
        self.table(t + "d0Tab", [x for row in d0s for x in row], wd)
        self.table(t + "d1Tab", [x for row in d1s for x in row], wd)
        self.table(t + "preTab", [x for row in pres for x in row], w)
        self.emit("/-- The certificate for the color %d. -/" % c)
        self.emit("def color%d : ColorTables where" % c)
        self.emit("  c := %d" % c)
        self.emit("  a := %d" % a)
        self.emit("  b := %d" % b)
        self.emit("  ne := %d" % ne)
        self.emit("  num := fun q => " + self.look(t + "numTab", "q"))
        self.emit("  dart := fun e => " + self.look(t + "dartTab", "e"))
        self.emit("  sig := fun e => " + self.look(t + "sigTab", "e"))
        self.emit("  w := %d" % w)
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
        idx = "Nat.add (Nat.mul %d q0) v" % nv
        self.emit("  d0 := fun q0 v => " + self.look(t + "d0Tab", idx))
        self.emit("  d1 := fun q0 v => " + self.look(t + "d1Tab", idx))
        self.emit("  pre := fun q0 v => " + self.look(t + "preTab", idx))
        self.emit()

    # --------------------------------------- mirror of the Lean-side checks
    def simulate(self, K):
        code, nv, per = self.code, self.nv, self.per
        ne, left, right, sig, adj = K["ne"], K["left"], K["right"], K["sig"], K["adj"]
        lim, sys_ = K["lim"], K["sys"]
        assert sys_ <= lim + 1 and lim < sys_ + 3, (lim, sys_)
        nodes = closed = 0
        for q0 in range(per):
            d0, d1, pre = K["d0"][q0], K["d1"][q0], K["pre"][q0]
            e0 = K["num"][q0]
            s, v0 = left[e0], right[e0]
            assert pre[s] == 0 and d0[s] == 0
            for e in range(ne):
                for u, v in ((left[e], right[e]), (right[e], left[e])):
                    assert d0[u] <= d0[v] + 1
                    assert d1[u] <= (d1[v] if pre[u] ^ sig[e] == pre[v] else d0[v]) + 1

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
                ers = [lab(K["fR"][e]) for e in acc]
                R = [r for r in dict.fromkeys(els) if els.count(r) % 2 == 1]
                return sys_ <= len(acc) and els == ers and lim < len(acc) + len(R)

            def dfs(b, v, sg, vis, acc):
                nonlocal nodes, closed
                nodes += 1
                if b == 0:
                    return True
                for e, u in adj[v]:
                    s2 = sg ^ sig[e]
                    if u == s:
                        if s2 != 0:
                            closed += 1
                            if not ok([e] + acc):
                                print("  FAILING closed walk", [e] + acc)
                                return False
                    elif u in vis:
                        continue
                    elif b - 1 < (d1[u] if s2 == pre[u] else d0[u]):
                        continue
                    elif not dfs(b - 1, u, s2, vis | {u}, [e] + acc):
                        return False
                return True
            assert dfs(lim - 1, v0, sig[e0], {v0}, [e0]), "search fails"
        print("  color %d: ne=%d w=%d dmax=%d  dfs nodes %d, closed walks %d" % (
            K["c"], ne, K["w"], K["dmax"], nodes, closed))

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
            for i in range(0, len(vals), 12):
                self.emit("    " + ", ".join(map(str, vals[i:i + 12])) + ("," if i + 12 < len(vals) else ""))
            self.emit("  ]")
            self.emit()


def main():
    spec, L, name, path = sys.argv[1], int(sys.argv[2]), sys.argv[3], sys.argv[4]
    colors = [int(x) for x in sys.argv[5].split(",")] if len(sys.argv) > 5 else [0, 1]
    g = Gen(spec, L)
    code = g.code
    dres, dstr, sres, sshr = code.bounds()
    print("%s L=%d: n=%d nv=%d b1=%d per=%d dres=%d dstring=%d R-systoles %s" % (
        spec, L, code.n, code.nv, code.b1, code.per, dres, dstr, sres))
    g.emit("module")
    g.emit()
    g.emit("public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Instance")
    g.emit()
    g.emit("/-!")
    g.emit("# Certificate data for the color code `%s`, side length %d" % (spec, L))
    g.emit()
    g.emit("Generated by `scripts/hypcolor/gen.py %s %d %s`; do not edit. The code has" % (spec, L, name))
    g.emit("%d qubits; the tables certify the distance %d." % (code.n, dstr))
    g.emit("-/")
    g.emit()
    g.emit("@[expose] public section")
    g.emit()
    g.emit("namespace Quantum.Stabilizer.HyperbolicColor.%s" % name)
    g.emit()
    g.emit("open ColorSurface")
    g.emit()
    g.base()
    g.sym()
    for c in colors:
        g.color(c, dstr - 2, sres[c])
    g.witness(dstr)
    g.emit("end Quantum.Stabilizer.HyperbolicColor.%s" % name)
    with open(path, "w") as f:
        f.write("\n".join(g.out) + "\n")
    print("wrote %s: %d lines" % (path, len(g.out)))
    # the rank certificate goes to a file of its own, so that adding it does
    # not invalidate the checks that depend on `Data`
    g.out = []
    g.emit("module")
    g.emit()
    g.emit("public import QEC.Stabilizer.Framework.ColorSurface.Certificate.RankTables")
    g.emit("public import QEC.Stabilizer.Codes.HyperbolicColor.%s.Data" % name)
    g.emit()
    g.emit("/-!")
    g.emit("# Rank certificate for the color code `%s`, side length %d" % (spec, L))
    g.emit()
    g.emit("Generated by `scripts/hypcolor/gen.py`; do not edit. A peeling order on the")
    g.emit("%d vertices, which shows that the checks have rank %d." % (code.nv, code.nv - 2))
    g.emit("-/")
    g.emit()
    g.emit("@[expose] public section")
    g.emit()
    g.emit("namespace Quantum.Stabilizer.HyperbolicColor.%s" % name)
    g.emit()
    g.emit("open ColorSurface")
    g.emit()
    g.rank()
    g.emit("end Quantum.Stabilizer.HyperbolicColor.%s" % name)
    rank_path = os.path.join(os.path.dirname(path), "Rank.lean")
    with open(rank_path, "w") as f:
        f.write("\n".join(g.out) + "\n")
    print("wrote %s: k = %d" % (rank_path, g.k))
    c1, c2 = colors
    quoted = sys.argv[6] if len(sys.argv) > 6 else ""
    code_path = os.path.join(os.path.dirname(path), "Code.lean")
    split = len(sys.argv) > 7 and sys.argv[7] == "split"
    params = dict(name=name, spec=spec, L=L, n=code.n, nv=code.nv, d=dstr, lim=dstr - 2,
                  c1=c1, c2=c2, quoted=quoted, k=g.k)
    blocks = {c: COLOR_BLOCK % dict(c=c, starts=start_block(c, code.per)) for c in colors}
    if split:
        # one file per color, so that no single build step runs for long
        for c in colors:
            cpath = os.path.join(os.path.dirname(path), "Color%d.lean" % c)
            with open(cpath, "w") as f:
                f.write(COLOR_FILE % dict(name=name, spec=spec, L=L, c=c, block=blocks[c]))
            print("wrote %s" % cpath)
        params["imports"] = "\n".join(
            ["public import QEC.Stabilizer.Codes.HyperbolicColor.%s.Color%d" % (name, c) for c in colors]
            + ["public import QEC.Stabilizer.Codes.HyperbolicColor.%s.Rank" % name])
        params["blocks"] = ""
    else:
        params["imports"] = "public import QEC.Stabilizer.Codes.HyperbolicColor.%s.Rank" % name
        params["blocks"] = "\n" + blocks[c1] + "\n" + blocks[c2]
    with open(code_path, "w") as f:
        f.write(CODE_TEMPLATE % params)
    print("wrote %s" % code_path)


COLOR_BLOCK = """theorem color%(c)d_static : color%(c)d.staticCheck tables = true := by decide +kernel

%(starts)s

theorem color%(c)d_valid : color%(c)d.Valid tables sym.per :=
  color%(c)d.valid_of_check tables color%(c)d_static color%(c)d_start
"""

COLOR_FILE = """module

public import QEC.Stabilizer.Codes.HyperbolicColor.%(name)s.Data

/-!
# The color code `%(spec)s`, side length %(L)d: the certificate of color %(c)d

Generated by `scripts/hypcolor/gen.py`; do not edit. The kernel checks of the
tree-cotree certificate and of the cycle searches for the color `%(c)d`.
-/

@[expose] public section

namespace Quantum.Stabilizer.HyperbolicColor.%(name)s

open ColorSurface

%(block)s
end Quantum.Stabilizer.HyperbolicColor.%(name)s
"""


def start_block(c, per):
    """One kernel-checked theorem per base dart (each check gets its own kernel
    cache, so memory does not accumulate over the starts), and their union."""
    out = []
    for q0 in range(per):
        out.append("theorem color%d_start_%d : color%d.startCheck tables %d = true := by decide +kernel"
                   % (c, q0, c, q0))
        out.append("")
    out.append("theorem color%d_start : ∀ q0 < sym.per, color%d.startCheck tables q0 = true := by" % (c, c))
    out.append("  intro q0 hq0")
    out.append("  change q0 < %d at hq0" % per)
    out.append("  interval_cases q0")
    for q0 in range(per):
        out.append("  · exact color%d_start_%d" % (c, q0))
    return "\n".join(out)


CODE_TEMPLATE = """module

%(imports)s

/-!
# The semi-hyperbolic color code `%(spec)s`, side length %(L)d: `[[%(n)d, %(k)d, %(d)d]]`

Generated by `scripts/hypcolor/gen.py`; do not edit. The color code of the
tiling `%(spec)s` of arXiv:2610.03682 with side length %(L)d, on %(n)d qubits.
%(quoted)s

`stabilizerCodeWithDistance` gives its parameters `[[%(n)d, %(k)d, %(d)d]]`.
Everything is checked by the kernel from the tables of `Data` and `Rank`:

* `tables_valid`, `sym_valid`: the tables describe a colored triangulation
  with three automorphisms that move every triangle into the base triangle;
* `color%(c1)d_valid`, `color%(c2)d_valid`: for the colors `%(c1)d` and `%(c2)d`, the
  tree-cotree certificate and the search over the simple nontrivial cycles of
  the restricted lattice of length at most `%(lim)d` through a base edge;
* `witnessX`, `witnessZ`: a zero-syndrome chain of weight `%(d)d` and a
  zero-syndrome chain meeting it in an odd number of qubits;
* `rank_check`: a peeling order on the vertices, which gives the number of
  logical qubits.
-/

@[expose] public section

namespace Quantum.Stabilizer.HyperbolicColor.%(name)s

open ColorSurface StabilizerGroup

theorem tables_valid : tables.Valid := tables.valid_of_check (by decide +kernel)

theorem sym_valid : sym.Valid tables := sym.valid_of_check tables (by decide +kernel)
%(blocks)s
/-- The colored triangulation: %(n)d triangles, %(nv)d vertices. -/
def triangulation : ColorTriangulation := Tables.toTriangulation tables_valid

/-- The checks have rank `%(nv)d - 2`: the code has `%(k)d` logical qubits. -/
theorem finrank_H1 : Module.finrank (ZMod 2) triangulation.homologicalCode.H1 = %(k)d :=
  (Tables.finrank_H1 tables_valid (rank.valid_of_check tables rank_check) (by decide)).trans
    (by decide)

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
  Tables.hasCodeDistance (X := witnessX) (Z := witnessZ) tables_valid sym_valid
    color%(c1)d_valid color%(c2)d_valid (by decide) (by decide) (by decide) (by decide)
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
