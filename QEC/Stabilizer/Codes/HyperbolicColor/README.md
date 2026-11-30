# Semi-hyperbolic color codes

Color codes on triangle-group tilings of closed hyperbolic surfaces and their
fine-grainings, from arXiv:2610.03682 (Higgott, Sayginel et al., "Low-Overhead
Quantum Error Correction with Boundary-Connected Planar Modules"). The paper
gives the distance of many of these codes only as a range `dres ≤ d ≤ dstring`.
Each instance here carries a kernel-checked proof of its exact distance, which
is `dstring`.

Import `QEC.Stabilizer.Codes.HyperbolicColor`. The namespace of an instance is
`Quantum.Stabilizer.HyperbolicColor.<Name>`.

## Certified codes

- `C1344`: `8.8.8 △(4,4,4)₂₇₁`, side 1; quoted `[[1344, 340, 10–12]]`; `d = 12`.
- `C2688`: `14.16.16 △(7,8,8)₁₈₉`, side 1; quoted `[[2688, 1636, 6–8]]`; `d = 8`.
- `C1600`: `8.8.8 △(4,4,4)₁₀₉`, side 2; quoted `[[1600, 104, 14–16]]`; `d = 16`.
- `C5376a`: `8.8.8 △(4,4,4)₂₇₁`, side 2; quoted `[[5376, 340, 18–20]]`; `d = 20`.
- `C2048`: `8.8.8 △(4,4,4)₅₈`, side 4; quoted `[[2048, 36, 20–24]]`; `d = 24`.
- `C5376b`: `8.8.8 △(4,4,4)₉₆`, side 4; quoted `[[5376, 88, 26–28]]`; `d = 28`.
- `C6912`: `12.12.12 △(6,6,6)₄₄₅`, side 4; quoted `[[6912, 220, 20–24]]`;
  `d = 24`.

Each has

- `triangulation : ColorTriangulation`, the 3-colored triangulation dual to the
  tiling (one qubit per triangle, one X and one Z check per vertex);
- `hasCodeDistance : HasCodeDistance triangulation.stabilizerCode d`;
- `stabilizerCodeWithDistance :
  StabilizerCodeWithDistance n (dim₂ H₁) d`.

The number of logical qubits appears as the dimension of the homology of the
code's chain complex, not yet as the numeral the paper quotes: that needs a
rank certificate (`n − 2·(nv − 2)` for a connected surface with `nv`
vertices), which is not written.

## How a distance is proved

The general theory is `QEC/Stabilizer/Framework/ColorSurface/`. Fix a color
`c`; a qubit is a dart of the shrunk lattice of `c`, and a chain of qubits
restricts to a chain `γ` of the restricted lattice `R_c`, with weight
`|γ| + 2|F|`.

1. A chain is a stabilizer iff its restrictions to two colors are
   null-homologous (`boundaries_eq_resBoundaries_inf`), so it is enough to
   bound, for two colors, the zero-syndrome chains with nontrivial restriction.
2. For one color, `lt_chainWeight_of_search` reduces this to a search over the
   simple closed walks of `R_c` through a few base edges, of length at most
   `d − 2` and nonzero homology signature. For each walk found, the connected
   components of its edges in the shrunk lattice that contain an odd number
   of edges each cost one more pair of qubits.
3. The upper bound is an explicit zero-syndrome list of `d` qubits together
   with a zero-syndrome list meeting it in an odd number of qubits.

`Data.lean` holds the tables (triangulation, automorphisms, edge numbering,
signatures with a tree–cotree certificate, search potentials, witnesses) and
`Code.lean` the checks, each a `decide +kernel`. Nothing in the generator is
trusted.

## Regenerating

```
python3 scripts/hypcolor/gen.py SPEC L NAME OUT/Data.lean c1,c2 "doc line"
```

The tilings are constructed by `tools/hypdist` (not part of this repository;
set `HYPDIST`). The script mirrors the Lean checks in Python and fails early
on a bad certificate. Build an instance through the memory guard, one at a
time:

```
scripts/hypcolor/guard.sh env LEAN_NUM_THREADS=1 \
  lake build QEC.Stabilizer.Codes.HyperbolicColor.C1344.Code
```

Build times on a laptop: 10 s (`C1344`) to 100 s (`C5376b`). `C6912` has many
more cycles to check (4272 per color); it is generated with a final argument
`split`, which puts the checks of each color in a file of its own
(`Color0.lean`, `Color2.lean`, about 160 s each).

## What the certificate does not cover

The search handles the codes for which, on two colors, a short nontrivial
cycle is a single simple cycle (`lim < sys + 3`) and the count of odd
components already excludes it. That is 18 of the 25 codes whose distance the
paper leaves open. The other 7 need a genuine minimum T-join bound or pairs of
cycles; they are not formalized.
