# Color codes on triangulated closed surfaces

The theory of color codes on a 3-colorable trivalent tiling of a closed
surface, orientable or not, in the dual picture of a triangulation with
3-colored vertices (`ColorTriangulation`: one qubit per triangle, one X and
one Z check per vertex), and the kernel-checked certificates that prove the
distance of a concrete one.

Import `QEC.Stabilizer.Framework.ColorSurface`. The namespace is
`Quantum.Stabilizer.ColorSurface`.

**This directory holds no code instance.** The certified codes (the
semi-hyperbolic color codes of arXiv:2610.03682, up to `[[238080, 9304, 32]]`)
are generated files with heavy kernel checks, and are kept in the downstream
repository
[hyperbolic-color-distance-lean](https://github.com/QECLean/hyperbolic-color-distance-lean),
which pins this library, in the
same way as [bb-distance-lean](https://github.com/QECLean/bb-distance-lean)
holds the bivariate bicycle case studies. What a downstream instance uses of
this directory is listed under "The interface of an instance" below; treat
those declarations as public API (a rename needs a `CHANGELOG.md` line).

## Layout

- `Triangulation`: `ColorTriangulation`, its self-dual CSS chain complex and
  its stabilizer code.
- `Restriction`, `Star`: the restriction of a chain to one color, the codeword
  condition and the weight identity.
- `Distance`: the two-color stabilizer criterion and the distance as a minimum
  over two colors (`hasCodeDistance_min`).
- `Hexagon`: the closed formula when every face of one color is a hexagon
  (`hasCodeDistance_of_hexagonal`).
- `Symmetry`: automorphisms and the reduction of a search to base edges.
- `Rank`, `Connected`: the number of logical qubits, `n − 2 (nv − 2)` for `nv`
  vertices, from a peeling order (`finrank_H1_eq`) or from connectivity alone
  (`finrank_H1_eq_of_connected`). The checks of the three colors have the same
  sum, and on a connected triangulation there is no other relation.
- `Subdivision`: the midpoint subdivision of a colored triangulation.
- `Certificate/`: triangulations and certificates as tables of numbers, their
  Boolean checks and the soundness theorems. Its umbrella
  (`Certificate.lean`) describes each file.

## How a distance is proved

Fix a color `c`; a qubit is a dart of the shrunk lattice of `c`, and a chain
of qubits restricts to a chain `γ` of the restricted lattice `R_c`, with
weight `|γ| + 2|F|`, where `F` is the set of edges carrying two darts.

1. A chain is a stabilizer iff its restrictions to two colors are
   null-homologous (`boundaries_eq_resBoundaries_inf`), so it is enough to
   bound, for two colors, the zero-syndrome chains with nontrivial restriction
   (`Tables.hasCodeDistance`). When the triangulation has a symmetry that
   moves one color to another (`IsAutPerm`, checked from `ColorSymTables`),
   the bound for one color gives the bound for the other
   (`Tables.hasCodeDistance_of_colorSym`), and only one color is searched.
2. For one color, `lt_chainWeight_of_search` reduces this to a search over the
   simple closed walks of `R_c` through a few base edges, of length at most
   `d − 2` and nonzero homology signature. Each walk found needs a lower bound
   on `2|F|`, which is a minimum T-join in the shrunk lattice:
   - the connected components of its edges that contain an odd number of
     edges each cost one more pair of qubits (`okWalk`);
   - a chain of nested odd cuts, each the previous one with all its neighbors,
     costs a pair of qubits per cut (`okCut`,
     `two_mul_le_fullWeight_of_cuts`).

   The search is ordered. The triangles are numbered `g · per + t`, and the
   automorphisms preserve the *type* `t` of a triangle; the type of an edge
   is the smaller type of its two darts (`etab`). An automorphism moves a
   least-type dart of a cycle into the base triangle
   (`exists_isAut_res_min`), so the search from a base dart of type `t` only
   crosses edges of type at least `t`. Each cycle is then found from one
   rotation instead of all of them.

   The restricted lattice has no table of its own. An edge is named by the
   smaller of its two triangles, the steps at a vertex are found by walking
   around it (`Tables.starAdj`), and the search potentials (the distance to
   the start, and the least length of a way back that is compatible with the
   signature) are stored on a ball of radius `(d − 2) / 2` around the start
   only. Outside the ball they take a default value at which the search
   stops (`NearOK`, `stepOK_of_near`).
3. A minimum-weight restriction is a single simple cycle as long as
   `d − 2 < sys + g`, where `sys` is the restricted systole and `g` bounds the
   girth of `R_c`: `g = 3` (no parallel edges) always, and `g = 5` when the
   certificate also checks that no vertex lies on a cycle of length four
   (`SquareOK`).
4. Further above the systole, for `d − 2 < sys + 12` in a bipartite restricted
   lattice without cycles of length four (girth at least six), a
   minimum-weight restriction is one nontrivial simple cycle `W` and at most
   one more simple cycle `β` of at most `d − 2 − sys` edges
   (`lt_chainWeight_of_search_rest`, file `TwoCycles.lean`;
   `Tables.hasCodeDistance_of_colorSym_rest`). Two searches are certified:
   - the search of step 2, in which each walk `W` is settled by a bound that
     holds whatever `β` is: the odd components as before, or nested sets of
     vertices, each the previous one with all its neighbors, of which enough
     are closed odd cuts of `W` (`okCutSkip`). A second cycle of `b` edges
     that lies in a ball of radius `b / 4` of the shrunk lattice spoils at
     most `b / 2` of the cuts, and it adds `b` to the weight
     (`length_add_two_mul_card_le_chainWeight`);
   - a search over all the cycles of at most `d − 2 − sys` edges through a
     base edge, which checks that each has an even number `b` of edges and
     lies in such a ball (`okShort`).
5. The upper bound is an explicit zero-syndrome list of `d` qubits together
   with a zero-syndrome list meeting it in an odd number of qubits
   (`Certificate/Instance.lean`). It uses none of the restriction theory.

## Certificates pass to a subdivision

The midpoint subdivision cuts every triangle into four along the midpoints of
its sides. On tables it is *computed*, not stored (`Tables.subdivide`: the
triangle `q` becomes `4 q + i`, the corner at its vertex of color `i` for
`i < 3` and the center for `i = 3`), and what a certificate needs of it is
checked on the original triangulation and passed on by theorems. `Tables.Good`
collects it, and `Tables.Good.subdivide` is the step:

- the tables are valid, and so are the automorphisms, which act on `4 q + i`
  through `q`, and the symmetry that permutes the colors
  (`SymTables.subdivide_valid`, `ColorSymTables.subdivide_valid`);
- the walk around every vertex closes up, after six steps around a midpoint;
- the triangulation is connected, which gives the number of logical qubits
  (`Tables.Good.finrank_H1`);
- the restricted lattices have no parallel edges (`Tables.noPar_subdivide`),
  because no two triangles of the original share two sides;
- signatures that detect the homology of a restricted lattice do so in the
  subdivision, with the signature of a side moved to the side between a center
  and its corner (`Tables.detects_subdivide`). The tree–cotree certificate
  (`HomTables`) therefore has the size of the original triangulation, a
  sixteenth of the code after two subdivisions.

A lookup in the tables of a subdivision is a few divisions by four and one
lookup in the original tables, and costs little more than a stored one.

## The kernel's memory, and why checks are cut up

Read this before changing a Boolean check in `Certificate/`: a check that is
correct but reduces badly will exhaust memory downstream, and nothing in this
repository's build will show it.

The kernel keeps every intermediate term of one `decide +kernel` until the
theorem ends, a few kilobytes per reduction step. Three rules follow, and the
checks are written so that a generator can apply them:

- tables are small blocks behind a tree of definitions, never one big
  number (a lookup then copies one block, not the table);
- a check over a table is one theorem per range of a few hundred entries
  (`Tables.checkIn lo hi`, …, joined by `seg_join` and closed by
  `forall_lt_of_seg`);
- a search costs about 0.7 MB per node, so a search of more than about two
  thousand nodes is cut into the searches below its branches
  (`SearchData.dfsSub`, `searchSub_of_children`), one theorem per part.

A check should use a few big-number operations per step. Tables are meant to
be `noncomputable` downstream: they are only ever reduced by the kernel, and
compiling them would multiply the size of the build products.

## The interface of an instance

A downstream instance imports `Certificate.Level` and `Certificate.Instance`
(and `Certificate.ColorTablesRestSound` for step 4), and is assembled from:

- `Tables`, `SymTables`, `SideTables`, `ColorSymTables`, `HomTables`,
  `ColorTables` and their `Valid` predicates, each proved from `checkIn`
  ranges;
- `Tables.Good`, `Tables.Good.subdivide`, `Tables.Good.finrank_H1`;
- `Tables.hasCodeDistance`, `Tables.hasCodeDistance_of_colorSym`,
  `Tables.hasCodeDistance_of_colorSym_rest`;
- `ColorTriangulation.stabilizerCodeOfFinrank` and
  `hasCodeDistance_stabilizerCodeOfFinrank`, which turn the chain-complex code
  and its distance into a `StabilizerCode n k` with the stated `k`.

## What the certificate does not cover

The certificates cover `d − 2 < sys + 5` (one cycle) and, with two searches,
`d − 2 < sys + 12` (a cycle and a short second one); the second regime is
implemented only for a triangulation with a color-moving symmetry. A code
whose distance is further above its restricted systole, where the restriction
can consist of three cycles or of two long ones, would need a new argument.
