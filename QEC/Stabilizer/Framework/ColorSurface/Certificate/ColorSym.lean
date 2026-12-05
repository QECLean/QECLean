module

public import QEC.Stabilizer.Framework.ColorSurface.Symmetry
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Tables

/-!
# A symmetry that permutes the colors, as tables

Most colored triangulations that come from a triangle group have symmetries
that permute the three colors. `ColorSymTables` holds one: a permutation `map`
of the triangles with its inverse, and a permutation `perm` of the colors with
its inverse, such that the neighbor across the side of color `c` goes to the
neighbor across the side of color `perm c`.

With it a lower bound proved for one color holds for another
(`ColorSymTables.le_chainWeight`), so that a distance certificate needs the
cycle search of one color only.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

/-- A symmetry of a table triangulation that permutes the colors. -/
structure ColorSymTables where
  /-- The image of a triangle. -/
  map : ℕ → ℕ
  /-- The preimage of a triangle. -/
  inv : ℕ → ℕ
  /-- The image of a color. -/
  perm : ℕ → ℕ
  /-- The preimage of a color. -/
  pinv : ℕ → ℕ

namespace ColorSymTables

variable (D : Tables) (Z : ColorSymTables)

/-- The local conditions at the triangle `q`. -/
def OKAt (q : ℕ) : Prop :=
  Z.map q < D.n ∧ Z.inv q < D.n ∧ Z.inv (Z.map q) = q ∧ Z.map (Z.inv q) = q ∧
    Z.map (D.nb 0 q) = D.nb (Z.perm 0) (Z.map q) ∧
    Z.map (D.nb 1 q) = D.nb (Z.perm 1) (Z.map q) ∧
    Z.map (D.nb 2 q) = D.nb (Z.perm 2) (Z.map q)

instance (q : ℕ) : Decidable (Z.OKAt D q) := by
  unfold OKAt
  infer_instance

/-- The conditions on the permutation of the colors. -/
def PermOK (c : ℕ) : Prop :=
  Z.perm c < 3 ∧ Z.pinv c < 3 ∧ Z.pinv (Z.perm c) = c ∧ Z.perm (Z.pinv c) = c

instance (c : ℕ) : Decidable (Z.PermOK c) := by
  unfold PermOK
  infer_instance

/-- The tables describe a symmetry of the triangulation `D`. -/
structure Valid : Prop where
  perm : ∀ c < 3, Z.PermOK c
  tri : ∀ q < D.n, Z.OKAt D q

/-- The Boolean check of `OKAt` on a range of triangles. -/
def checkIn (lo hi : ℕ) : Bool := allIn lo hi fun q => decide (Z.OKAt D q)

theorem ok_of_checkIn {lo hi : ℕ} (h : Z.checkIn D lo hi = true) :
    ∀ q, lo ≤ q → q < hi → Z.OKAt D q := forall_of_allIn h

variable {D Z}

/-- **One color from another.** A lower bound on the weight of the
zero-syndrome chains with nontrivial restriction to the color `a` holds for the
color `perm a` as well. -/
theorem le_chainWeight (hD : D.Valid) (hZ : Z.Valid D) {a : ℕ} (ha : a < 3) {W : ℕ}
    (h : ∀ x ∈ (Tables.toTriangulation hD).homologicalCode.cycles,
      x ∉ (Tables.toTriangulation hD).resBoundaries ⟨a, ha⟩ →
      W ≤ (Tables.toTriangulation hD).homologicalCode.chainWeight x)
    (x : Fin D.n → ZMod 2) (hx : x ∈ (Tables.toTriangulation hD).homologicalCode.cycles)
    (hnb : x ∉ (Tables.toTriangulation hD).resBoundaries ⟨Z.perm a, (hZ.perm a ha).1⟩) :
    W ≤ (Tables.toTriangulation hD).homologicalCode.chainWeight x := by
  let φ : Equiv.Perm (Fin D.n) :=
    { toFun := fun q => ⟨Z.map q, (hZ.tri q q.2).1⟩
      invFun := fun q => ⟨Z.inv q, (hZ.tri q q.2).2.1⟩
      left_inv := fun q => Fin.ext (hZ.tri q q.2).2.2.1
      right_inv := fun q => Fin.ext (hZ.tri q q.2).2.2.2.1 }
  let π : Equiv.Perm (Fin 3) :=
    { toFun := fun c => ⟨Z.perm c, (hZ.perm c c.2).1⟩
      invFun := fun c => ⟨Z.pinv c, (hZ.perm c c.2).2.1⟩
      left_inv := fun c => Fin.ext (hZ.perm c c.2).2.2.1
      right_inv := fun c => Fin.ext (hZ.perm c c.2).2.2.2 }
  have haut : (Tables.toTriangulation hD).IsAutPerm π φ := fun c (q : Fin D.n) => by
    apply Fin.ext
    change Z.map (D.nb c.val q.val) = D.nb (Z.perm c.val) (Z.map q.val)
    obtain ⟨-, -, -, -, h0, h1, h2⟩ := hZ.tri q q.2
    fin_cases c
    · exact h0
    · exact h1
    · exact h2
  exact haut.le_chainWeight (c := ⟨a, ha⟩) h x hx hnb

end ColorSymTables

end Quantum.Stabilizer.ColorSurface
