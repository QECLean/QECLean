module

public import QEC.Stabilizer.Framework.ColorSurface.Triangulation
public import QEC.Stabilizer.Framework.ColorSurface.Restriction
public import QEC.Stabilizer.Framework.ColorSurface.Star
public import QEC.Stabilizer.Framework.ColorSurface.Distance
public import QEC.Stabilizer.Framework.ColorSurface.Hexagon
public import QEC.Stabilizer.Framework.ColorSurface.Symmetry
public import QEC.Stabilizer.Framework.ColorSurface.Rank
public import QEC.Stabilizer.Framework.ColorSurface.Connected
public import QEC.Stabilizer.Framework.ColorSurface.Subdivision
public import QEC.Stabilizer.Framework.ColorSurface.Certificate

/-!
# Color codes on triangulated closed surfaces

The theory of color codes on a 3-colorable trivalent tiling of a closed
surface, orientable or not, in the dual picture of a triangulation with
3-colored vertices:

- `Triangulation`: the combinatorial data `ColorTriangulation`, its self-dual
  CSS chain complex and its stabilizer code.
- `Restriction`: the restriction of a chain to one color (qubits as darts of
  the shrunk lattice), the codeword condition and the weight identity
  `|x| = |γ| + 2|F|`.
- `Distance`: a chain is a stabilizer iff two of its restrictions are
  null-homologous; the distance as a minimum over two colors, the
  restricted-systole lower bound and the string upper bound.
- `Hexagon`: the closed formula for the distance when every face of one color
  is a hexagon.
- `Symmetry`: automorphisms and the reduction of a search to base edges.
- `Rank`, `Connected`: the number of logical qubits, `n - 2 (nv - 2)`, from a
  peeling order on the vertices or from connectivity.
- `Subdivision`: the midpoint subdivision of a triangulation, and what its
  restricted lattices inherit.
- `Certificate`: kernel-checked distance certificates for concrete codes.
-/
