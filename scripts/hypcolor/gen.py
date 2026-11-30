"""Generate the kernel-checked certificate of a semi-hyperbolic color code.

    python3 scripts/hypcolor/gen.py SPEC L NAME [--colors c1,c2]

SPEC and L are a tiling spec and a side length as in tools/hypdist/codes.txt;
NAME is the Lean namespace / file stem. The construction of the tiling is
imported from tools/hypdist (HYPDIST environment variable, default: the
untracked directory of the main checkout); everything written to the Lean file
is re-checked by the kernel, so none of this script is trusted.
"""
import os, sys
from collections import deque

HYPDIST = os.environ.get("HYPDIST", "/Users/stavanjain/Code/QECLean/tools/hypdist")
sys.path.insert(0, HYPDIST)
from hyp import Code  # noqa: E402
from tilings import tiling  # noqa: E402


def pack(values, width):
    x = 0
    for i, v in enumerate(values):
        assert 0 <= v < (1 << width), (v, width)
        x |= v << (width * i)
    return x


def bits(m):
    return max(1, int(m).bit_length())


class Gen:
    def __init__(self, spec, L):
        self.spec, self.L = spec, L
        self.code = code = Code(tiling(spec), L)
        self.n, self.nv = code.n, code.nv
        self.defs = []  # (name, lean term)

    def table(self, name, values, width=None):
        width = width or bits(max(values) if values else 0)
        self.defs.append((name + "Tab", "0x%x" % pack(values, width)))
        return width

    # -- the triangulation and its link certificate
    def base(self):
        code, n, nv = self.code, self.n, self.nv
        wq, wv = bits(n - 1), bits(nv - 1)
        self.wq, self.wv = wq, wv
        self.table("nb", [code.nb[q][c] for q in range(n) for c in range(3)], wq)
        self.table("vtx", [code.tri[q][c] for q in range(n) for c in range(3)], wv)
        self.table("col", code.vcol, 2)
        rep = [None] * nv
        for q in range(n):
            for c in range(3):
                f = code.tri[q][c]
                if rep[f] is None:
                    rep[f] = q
        lrank = [[0] * 3 for _ in range(n)]
        for f in range(nv):
            c = code.vcol[f]
            dist = {rep[f]: 0}
            dq = deque([rep[f]])
            while dq:
                q = dq.popleft()
                for a in range(3):
                    if a != c:
                        q2 = code.nb[q][a]
                        if q2 not in dist:
                            dist[q2] = dist[q] + 1
                            dq.append(q2)
            for q, d in dist.items():
                lrank[q][c] = d
        self.wr = self.table("lrank", [lrank[q][c] for q in range(n) for c in range(3)])
        self.table("lrep", rep, wq)

    def lean_base(self, ns):
        out = []
        out.append("/-- The tables of the triangulation. -/")
        out.append("def tables : Tables where")
        out.append("  n := %d" % self.n)
        out.append("  nv := %d" % self.nv)
        out.append("  nb := fun c q => Nat.land (Nat.shiftRight nbTab (Nat.mul %d (Nat.add (Nat.mul 3 q) c))) %d" % (self.wq, (1 << self.wq) - 1))
        out.append("  vtx := fun c q => Nat.land (Nat.shiftRight vtxTab (Nat.mul %d (Nat.add (Nat.mul 3 q) c))) %d" % (self.wv, (1 << self.wv) - 1))
        out.append("  col := fun f => Nat.land (Nat.shiftRight colTab (Nat.mul 2 f)) 3")
        out.append("  lrep := fun f => Nat.land (Nat.shiftRight lrepTab (Nat.mul %d f)) %d" % (self.wq, (1 << self.wq) - 1))
        out.append("  lrank := fun c q => Nat.land (Nat.shiftRight lrankTab (Nat.mul %d (Nat.add (Nat.mul 3 q) c))) %d" % (self.wr, (1 << self.wr) - 1))
        return out


if __name__ == "__main__":
    spec, L, name = sys.argv[1], int(sys.argv[2]), sys.argv[3]
    g = Gen(spec, L)
    g.base()
    print(g.n, g.nv)
    with open(sys.argv[4], "w") as f:
        f.write("import QEC.Stabilizer.Framework.ColorSurface.Certificate.Tables\n\nopen Quantum.Stabilizer.ColorSurface\n\nnamespace %s\n\n" % name)
        for nm, val in g.defs:
            f.write("def %s : ℕ := %s\n\n" % (nm, val))
        f.write("\n".join(g.lean_base(name)) + "\n\n")
        f.write("theorem tables_check : tables.check = true := by decide +kernel\n\nend %s\n" % name)
