module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Walks
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.CycleSearch
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.TreeCotree
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.RestrictedGraph
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.LowerBound
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Tables
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.SearchTables
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Subdivide
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.SubdivideLift
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Detect
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.HomTables
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorTables
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorSym
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Level
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorTablesSound
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Instance
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.RankTables
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.TwoCycles
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorTablesRest
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorTablesRestSound

/-!
# Kernel-checked distance certificates for color codes on surfaces

The distance of a concrete color code is certified by a finite search over the
short nontrivial cycles of two restricted lattices:

- `Walks`: an even chain with no proper even subchain is a simple closed walk.
- `CycleSearch`: the search over closed walks with nonzero signature, on
  natural-number codes, with its soundness.
- `TreeCotree`: a linear-size certificate that signatures detect homology.
- `RestrictedGraph`: the restricted lattice as a graph on a type of edges.
- `LowerBound`: the lower bound for one color from a search.
- `Tables`, `SearchTables`, `ColorTables`, `ColorTablesSound`: triangulations
  and certificates as tables of numbers, their Boolean checks, and soundness.
- `Subdivide`, `SubdivideLift`, `Level`: the tables of the midpoint
  subdivision of a table triangulation, computed from its tables, and the
  certificates that pass to it by theorems.
- `Detect`, `HomTables`: a tree–cotree certificate, on the tables of a
  tiling, that signatures detect the homology of a restricted lattice.
- `Instance`: the distance of a table code from two color certificates and an
  explicit logical operator.
- `RankTables`: the number of logical qubits of a table code from a peeling
  order on its vertices.
- `TwoCycles`, `ColorTablesRest`, `ColorTablesRestSound`: the same for a
  distance further above the restricted systole, where the restriction of a
  minimum-weight logical operator may be a cycle and a second, short one
  (`lt_chainWeight_of_search_rest`, `Tables.hasCodeDistance_of_colorSym_rest`).
-/
