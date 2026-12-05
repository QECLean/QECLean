# Changelog

QECLean follows [semantic versioning](https://semver.org/) with `v0.MINOR.PATCH`
tags. Below 1.0, a **MINOR** bump means a breaking change to the public API (a
declaration renamed, removed, or restated), and a **PATCH** bump means
proof-only, documentation, or performance changes. Every breaking change is
listed under *Breaking*, old name → new name where there is one.

The `v4.x` tags (`v4.30.0-rc2`, `v4.36.0-rc2`) are a separate scheme: Lean
toolchain tags, set automatically when `lean-toolchain` changes. Each release
below records the toolchain and mathlib revision it was built against.

See [RELEASING.md](RELEASING.md) for how to cut a release.

## [Unreleased]

### Added

- `Framework/ColorSurface`: color codes on 3-colored triangulations of closed
  surfaces (`ColorTriangulation`). The restriction of a chain to one color and
  the weight identity; a chain is a stabilizer iff two of its restrictions are
  null-homologous (`boundaries_eq_resBoundaries_inf`); the distance as a
  minimum over two colors (`hasCodeDistance_min`); the restricted-systole
  bound; the closed formula when one color has only hexagonal faces
  (`hasCodeDistance_of_hexagonal`).
- `Framework/ColorSurface/Certificate`: kernel-checked distance certificates
  (`lt_chainWeight_of_search`, `Tables.hasCodeDistance`): a search over the
  short simple cycles of the restricted lattice, each settled by its odd
  components or by nested odd cuts (`two_mul_le_fullWeight_of_cuts`), in the
  regime `d - 2 < sys + 3`, or `d - 2 < sys + 5` without cycles of length four
  (`Multigraph.four_lt_card_support`). Long searches are cut into parts
  (`SearchData.dfsSub_of_children`). The search is ordered by a type that the
  automorphisms preserve, so that each cycle is found from one rotation
  (`exists_isAut_res_min`), and a symmetry that permutes the colors
  (`IsAutPerm`, `ColorSymTables`) reduces the two color certificates to one
  (`Tables.hasCodeDistance_of_colorSym`).
  Further above the systole, for `d - 2 < sys + 12` in a bipartite restricted
  lattice without cycles of length four, the restriction is a cycle and at
  most one more short cycle, and two searches certify the bound
  (`lt_chainWeight_of_search_rest`, `ColorTables.ValidRest`,
  `Tables.hasCodeDistance_of_colorSym_rest`).
- `Framework/ColorSurface/Rank`, `Connected`: the number of logical qubits of
  a color code on a connected surface, `n - 2 (nv - 2)`, from a peeling order
  on the vertices (`finrank_H1_eq`) or from connectivity alone
  (`finrank_H1_eq_of_connected`).
- `Framework/ColorSurface/Subdivision`: the midpoint subdivision of a colored
  triangulation (`ColorTriangulation.Subdivision`). Signatures that detect the
  homology of a restricted lattice do so in the subdivision
  (`Subdivision.detects`), whose restricted lattices have no parallel edges
  (`Subdivision.noPar`). On tables the subdivision is computed, not stored
  (`Tables.subdivide`, `SideTables`), and the certificates of a triangulation
  pass to it by theorems (`Tables.Good.subdivide`, `Tables.detects_subdivide`,
  `SymTables.subdivide_valid`, `ColorSymTables.subdivide_valid`), so that a
  fine-grained code is certified from the tables of its tiling. The
  per-color certificate (`ColorTables`) names an edge of the restricted
  lattice by its smaller triangle, finds the steps at a vertex by walking
  around it (`Tables.starAdj`) and stores the search potentials on a ball
  around the start only (`NearOK`); the tree–cotree certificate of the
  tiling is `HomTables`.
- `Codes/HyperbolicColor`: 25 semi-hyperbolic color codes of arXiv:2610.03682
  as `StabilizerCodeWithDistance n k d`, from `[[1344, 340, 12]]` to
  `[[238080, 9304, 32]]`, with the exact distances the paper leaves as ranges;
  the list is in the README of the directory. Those on more than 20 000
  qubits are in the separate target `QECHyperbolicLarge`.

## [0.2.0] — 2026-11-19

The first versioned release. Changes are relative to the toolchain tag
`v4.36.0-rc2` (`ba47965`), the last tagged state of the library.

Built with Lean `v4.36.0-rc2` and mathlib `527b85a` (pinned in
`lake-manifest.json`).

### Added

- `Framework/Symplectic/DistanceDecide.lean`: the distance of a code given by a
  literal presentation, by `decide`. `presentation.hasCodeDistance_of_decide g
  (by decide +kernel) (by decide +kernel)` is the whole proof, for any `d`, CSS
  or not, degenerate or not. Supporting API: `NQubitPauliOperator.ofWeight`
  (all operators of a given weight, `mem_ofWeight`), `NQubitPauliOperator.cons`,
  `InSpan` / `inSpan_iff`, `Harmless`, `NoLogicalBelow`, `IsLogicalWitness`,
  `isNontrivialLogicalOperator_of_isLogicalWitness` (no anticommuting partner
  needed), `not_isNontrivialLogicalOperator_of_harmless`.
- `StabilizerCode.Presentation.mem_centralizer_iff`: centralizer membership as
  commuting with each generator, so `presentation.mem_centralizer_iff.2
  (by decide)` for a literal code.
- `commute_list_of_listToSet_eq`: pairwise commutation over a list from the
  same statement over a set with the same elements.
- `CHANGELOG.md`, `CITATION.cff`, `RELEASING.md`, and a release workflow that
  checks the tag against `lakefile.toml` and `CITATION.cff`.

### Changed

- Every file is a Lean module (`module`, `public import`, `@[expose] public
  section`). A downstream *module* must `public import` QECLean modules; a
  plain (non-module) file can still `import` them.
- Pairwise commutation is stated over list membership (`∀ g ∈ L, ∀ h ∈ L, …`)
  everywhere: `StabilizerCode.Presentation.generators_commute`,
  `mkStabilizerFromGenerators`, and the `−I` lemmas. `listToSet` appears only
  under `Subgroup.closure`.
- The small literal codes (`Small/FiveQubit_5_1_3`, `Small/Shor9`,
  `Small/FourQubit_4_2_2`, `Small/SixQubit_6_2_2`, `Small/CSS_4_1_2`) prove
  their distance with `hasCodeDistance_of_decide`; `Small/Steane7` keeps the
  column condition. All seven literal codes (with `Repetition/Three`) decide
  their presentation fields inline.

### Breaking

Framework:

- Removed `instDecidablePairwiseCommuteListToSet` (commutation is stated over
  the list; `instDecidablePairwiseCommute` decides it).
- `mkStabilizerFromGenerators` and the `−I` lemmas take
  `h_comm : ∀ g ∈ L, ∀ h ∈ L, g * h = h * g` instead of the `listToSet` form.
  Bridge an old-form proof with `commute_list_of_listToSet_eq`.

Per code (in the code's namespace):

- `stabilizerGroup`, `stabilizerGroup_toSubgroup_eq`, `negIdentity_not_mem` in
  `Codes/Small/`, `Repetition/`, `Iceberg/N` and `QuantumHamming` → removed. Use
  `stabilizerCode.toStabilizerGroup`; `−I` is the presentation's default field.
  `Toric` and `RotatedSurface` keep their `stabilizerGroup`;
  `Toric.negIdentity_not_mem_packaged` → removed.
- `mem_centralizer_of_commute_list stabilizerGroup_toSubgroup_eq h` →
  `presentation.mem_centralizer_iff.2 h`.
- `stabilizerCode_toSubgroup_eq` (literal codes) → `presentation.toCode_toSubgroup`.
  The parametric families keep theirs.
- `generators_commute`, `AllPhaseZero_generatorsList`,
  `rowsLinearIndependent_generatorsList` (literal codes) → removed; use the
  fields `presentation.generators_commute`, `presentation.generators_phaseZero`,
  `presentation.generators_independent`. The parametric families keep theirs.
- Distance helpers of the codes now on `hasCodeDistance_of_decide` → removed:
  `minWeightPartner`, `minWeightLogical_weight`, `minWeightLogical_isNontrivial`,
  `minWeightLogical_mem_centralizer`, `minWeightPartner_mem_centralizer`,
  `minWeightLogical_anticommutes_minWeightPartner`, `weight_one_anticomm_witness`,
  `weight_two_anticomm_witness`, and in `Shor9` the column data `zRow`, `xRow`,
  `zOn_zRow_mem`, `xOn_xRow_mem`, `zRow_cover`, `xRow_cover`, `zRow_separate`,
  `xOn_pair_mem`, `zOn_pair_mem`, `zOn_pair_mem_blockChecks`, `blockChecks_mem`.
  `minWeightLogical` and `code_has_distance_*` keep their names and
  statements; `minWeightLogical_isNontrivial` is
  `isNontrivialLogicalOperator_of_isLogicalWitness (d := 3)
  presentation.toCode_toSubgroup (by decide +kernel)` (for distance 3).

[Unreleased]: https://github.com/QECLean/QECLean/compare/v0.2.0...HEAD
[0.2.0]: https://github.com/QECLean/QECLean/compare/v4.36.0-rc2...v0.2.0
