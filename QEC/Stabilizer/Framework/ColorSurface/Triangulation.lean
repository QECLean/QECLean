module

public import QEC.Stabilizer.Framework.Homological.SelfDual
public import QEC.Stabilizer.Framework.Homological.ToCode

/-!
# Color codes on triangulated closed surfaces

A color code lives on a trivalent tiling of a closed surface whose faces are
3-colored: one qubit per vertex of the tiling, and one X check and one Z check
per face. This file works with the dual picture, a triangulation of the
surface with properly 3-colored vertices:

* a triangle is a qubit; it has exactly one vertex of each color;
* a vertex is a face of the tiling, hence a check: its support is its star,
  the set of triangles around it;
* `nb c q` is the triangle across the side of `q` opposite its vertex of color
  `c`. The two triangles share their other two vertices.

`ColorTriangulation` records this data. The surface may be non-orientable, and
no embedding is used: the only global hypothesis is `link_connected`, which
says that the triangles around a vertex form a single cycle.

The checks are mutually orthogonal (`check_orth`): two checks overlap on a set
of triangles that is invariant under a fixed-point-free involution `nb c`.
Hence they define a self-dual CSS code, `homologicalCode`, with stabilizer
code `stabilizerCode` on `numQubits` qubits and `dim H₁` logical qubits.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

/-- A triangulation of a closed surface with properly 3-colored vertices, as
combinatorial data: the triangles `Q`, the vertices `V`, the three vertices
`vtx c q` of a triangle (one of each color `c : Fin 3`) and its three
neighbors `nb c q` (across the side opposite the vertex of color `c`). -/
structure ColorTriangulation where
  /-- The triangles: the physical qubits. -/
  Q : Type
  /-- The vertices: the faces of the dual trivalent tiling, one X check and one
  Z check each. -/
  V : Type
  /-- Decidable equality on triangles. -/
  decEqQ : DecidableEq Q
  /-- Decidable equality on vertices. -/
  decEqV : DecidableEq V
  /-- Finitely many triangles. -/
  finQ : Fintype Q
  /-- Finitely many vertices. -/
  finV : Fintype V
  /-- `nb c q` is the triangle across the side of `q` opposite its vertex of
  color `c`. -/
  nb : Fin 3 → Q → Q
  /-- `vtx c q` is the vertex of color `c` of the triangle `q`. -/
  vtx : Fin 3 → Q → V
  /-- The color of a vertex. -/
  col : V → Fin 3
  /-- Crossing a side twice returns to the same triangle. -/
  nb_nb : ∀ c q, nb c (nb c q) = q
  /-- No triangle is glued to itself along a side. -/
  nb_ne : ∀ c q, nb c q ≠ q
  /-- The vertex of color `c` of a triangle has color `c`. -/
  col_vtx : ∀ c q, col (vtx c q) = c
  /-- Two triangles glued along the side opposite the color `c` share their
  vertices of the other two colors. -/
  vtx_nb : ∀ a c, a ≠ c → ∀ q, vtx a (nb c q) = vtx a q
  /-- The link of a vertex is connected: any two triangles with the same
  vertex of color `c` are joined by a chain of triangles around that vertex,
  consecutive ones glued along a side through it. -/
  link_connected : ∀ c q q', vtx c q = vtx c q' →
    Relation.ReflTransGen (fun x y => ∃ a, a ≠ c ∧ y = nb a x) q q'
  /-- The number of physical qubits. -/
  numQubits : ℕ
  /-- A numbering of the triangles by qubit indices. -/
  qubitEquiv : Q ≃ Fin numQubits

namespace ColorTriangulation

attribute [instance] decEqQ decEqV finQ finV

variable (T : ColorTriangulation)

/-- There are `numQubits` triangles. -/
theorem card_Q : Fintype.card T.Q = T.numQubits := by
  rw [Fintype.card_congr T.qubitEquiv, Fintype.card_fin]

/-- Any two colors miss a third one. -/
lemma exists_ne_ne (a b : Fin 3) : ∃ c : Fin 3, c ≠ a ∧ c ≠ b := by
  revert a b
  decide

/-- Of three distinct colors, every color other than the third is one of the
first two. -/
lemma eq_or_eq_of_ne {a b c a' : Fin 3} (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b)
    (h : a' ≠ c) : a' = a ∨ a' = b := by
  revert a b c a'
  decide

/-- A function on triangles that is invariant under crossing the sides of one
color sums to zero: the triangles pair up. -/
theorem sum_eq_zero_of_nb_invariant (c : Fin 3) (φ : T.Q → ZMod 2)
    (h : ∀ q, φ (T.nb c q) = φ q) : ∑ q, φ q = 0 :=
  Finset.sum_involution (fun q _ => T.nb c q)
    (fun q _ => by rw [h]; exact CharTwo.add_self_eq_zero _)
    (fun q _ _ => T.nb_ne c q) (fun q _ => Finset.mem_univ _) (fun q _ => T.nb_nb c q)

/-- The check matrix: the check of the vertex `f` acts on the triangles
around `f`. -/
def check (f : T.V) (q : T.Q) : ZMod 2 := if T.vtx (T.col f) q = f then 1 else 0

/-- The check of a vertex does not change across a side of another color. -/
lemma check_nb {c : Fin 3} {f : T.V} (h : T.col f ≠ c) (q : T.Q) :
    T.check f (T.nb c q) = T.check f q := by
  unfold check
  rw [T.vtx_nb _ _ h]

/-- Any two checks overlap on an even number of triangles: for a color `c`
different from the colors of both vertices, the overlap is invariant under
`nb c`. -/
theorem check_orth (f g : T.V) : ∑ q, T.check f q * T.check g q = 0 := by
  obtain ⟨c, hf, hg⟩ := exists_ne_ne (T.col f) (T.col g)
  exact T.sum_eq_zero_of_nb_invariant c _ fun q => by
    rw [T.check_nb hf.symm, T.check_nb hg.symm]

/-- The self-dual CSS chain complex of the color code: one qubit per triangle,
one X check and one Z check per vertex. -/
@[implicit_reducible]
def homologicalCode : HomologicalCode :=
  SelfDual.homologicalCode T.check T.check_orth T.numQubits T.card_Q T.qubitEquiv

/-- The cycles of the color code are the chains of zero syndrome. -/
theorem cycles_eq : T.homologicalCode.cycles = LinearMap.ker (SelfDual.syndrome T.check) :=
  rfl

/-- The boundaries of the color code are the combinations of checks. -/
theorem boundaries_eq :
    T.homologicalCode.boundaries = LinearMap.range (SelfDual.checkCombination T.check) :=
  rfl

/-- The dual cycles of the color code are its cycles. -/
theorem dualCycles_eq_cycles : T.homologicalCode.dualCycles = T.homologicalCode.cycles :=
  SelfDual.dualCycles_eq_cycles _ _ _ _ _

/-- The dual boundaries of the color code are its boundaries. -/
theorem dualBoundaries_eq_boundaries :
    T.homologicalCode.dualBoundaries = T.homologicalCode.boundaries :=
  SelfDual.dualBoundaries_eq_boundaries _ _ _ _ _

/-- The color code of a 3-colored triangulated closed surface: a stabilizer
code on `numQubits` qubits whose stabilizer group is generated by the X check
and the Z check of every vertex. It encodes `dim H₁` logical qubits. -/
noncomputable def stabilizerCode :
    StabilizerGroup.StabilizerCode T.numQubits (Module.finrank (ZMod 2) T.homologicalCode.H1) :=
  T.homologicalCode.toStabilizerCode

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
