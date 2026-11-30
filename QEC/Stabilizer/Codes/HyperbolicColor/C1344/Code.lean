module

public import QEC.Stabilizer.Codes.HyperbolicColor.C1344.Data

/-!
# The hyperbolic color code `[[1344, k, 12]]`

The color code of the `8.8.8` tiling `△(4,4,4)₂₇₁` of arXiv:2610.03682 (Conder's
regular hypermap `RPH85.40`, a surface of genus 85), without fine-graining. The
paper quotes it as `[[1344, 340, 10–12]]`; `hasCodeDistance` shows that the
distance is `12`.

Everything is checked by the kernel from the tables of `Data`:

* `tables_valid`, `sym_valid`: the tables describe a colored triangulation
  with three automorphisms that move every triangle to triangle `0`;
* `color0_valid`, `color1_valid`: for the colors `0` and `1`, the tree–cotree
  certificate and the search over the simple nontrivial cycles of the
  restricted lattice of length at most `10` through one edge (541 nodes, 89
  cycles each);
* the lists `witnessX` and `witnessZ`: a zero-syndrome chain of weight `12`
  and a zero-syndrome chain meeting it in an odd number of qubits.
-/

@[expose] public section

namespace Quantum.Stabilizer.HyperbolicColor.C1344

open ColorSurface StabilizerGroup

theorem tables_valid : tables.Valid := tables.valid_of_check (by decide +kernel)

theorem sym_valid : sym.Valid tables := sym.valid_of_check tables (by decide +kernel)

theorem color0_static : color0.staticCheck tables = true := by decide +kernel

theorem color0_start : allBelow sym.per (fun q0 => color0.startCheck tables q0) = true := by
  decide +kernel

theorem color0_valid : color0.Valid tables sym.per :=
  color0.valid_of_check tables color0_static (allBelow_spec color0_start)

theorem color1_static : color1.staticCheck tables = true := by decide +kernel

theorem color1_start : allBelow sym.per (fun q0 => color1.startCheck tables q0) = true := by
  decide +kernel

theorem color1_valid : color1.Valid tables sym.per :=
  color1.valid_of_check tables color1_static (allBelow_spec color1_start)

/-- The colored triangulation: 1344 triangles, 504 vertices. -/
def triangulation : ColorTriangulation := Tables.toTriangulation tables_valid

/-- The color code has distance `12`. -/
theorem hasCodeDistance : HasCodeDistance triangulation.stabilizerCode 12 :=
  Tables.hasCodeDistance (X := witnessX) (Z := witnessZ) tables_valid sym_valid color0_valid
    color1_valid (by decide) (by decide) (by decide) (by decide) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) (by decide) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel)

/-- The hyperbolic color code on 1344 qubits with its distance `12`. The number
of logical qubits is the dimension of the homology of its chain complex. -/
noncomputable def stabilizerCodeWithDistance :
    StabilizerCodeWithDistance 1344 (Module.finrank (ZMod 2) triangulation.homologicalCode.H1)
      12 where
  toStabilizerCode := triangulation.stabilizerCode
  hasDistance := hasCodeDistance

end Quantum.Stabilizer.HyperbolicColor.C1344
