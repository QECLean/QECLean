module

public import QEC.Stabilizer.Framework.ColorSurface.Rank
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Tables

/-!
# The number of logical qubits of a table color code

`RankTables` is the peeling order of `ColorTriangulation.finrank_H1_eq` as
tables: `pos f` numbers every vertex but the two vertices `z1`, `z2`, `piv f`
is a triangle at `f` whose other two vertices are unnumbered or numbered
before `f`, and `inv` inverts `pos`. With valid tables the color code of
`D` encodes `D.n - 2 * (D.nv - 2)` logical qubits (`Tables.finrank_H1`).
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

/-- A peeling order on the vertices of a table triangulation. -/
structure RankTables where
  /-- The number of a vertex; `0` for the two unnumbered vertices. -/
  pos : ℕ → ℕ
  /-- A triangle at a numbered vertex whose other vertices come earlier. -/
  piv : ℕ → ℕ
  /-- The vertex with a given number. -/
  inv : ℕ → ℕ
  /-- The first unnumbered vertex. -/
  z1 : ℕ
  /-- The second unnumbered vertex. -/
  z2 : ℕ

namespace RankTables

variable (D : Tables) (R : RankTables)

/-- The local conditions at the vertex `f`. -/
def OKAt (f : ℕ) : Prop :=
  (R.pos f = 0 ∧ (f = R.z1 ∨ f = R.z2)) ∨
    (R.pos f ≠ 0 ∧ R.piv f < D.n ∧ D.col f < 3 ∧ D.vtx (D.col f) (R.piv f) = f ∧
      R.inv (R.pos f) = f ∧
      (0 ≠ D.col f → R.pos (D.vtx 0 (R.piv f)) < R.pos f) ∧
      (1 ≠ D.col f → R.pos (D.vtx 1 (R.piv f)) < R.pos f) ∧
      (2 ≠ D.col f → R.pos (D.vtx 2 (R.piv f)) < R.pos f))

instance (f : ℕ) : Decidable (R.OKAt D f) := by
  unfold OKAt
  infer_instance

/-- The peeling order is valid for the triangulation tables `D`. -/
def Valid : Prop := ∀ f < D.nv, R.OKAt D f

/-- The Boolean check of `Valid`. -/
def check : Bool := allBelow D.nv fun f => decide (R.OKAt D f)

theorem valid_of_check (h : R.check D = true) : R.Valid D := forall_lt_of_allBelow h

/-- The Boolean check of the conditions of `Valid` on a range of vertices. -/
def checkIn (lo hi : ℕ) : Bool := allIn lo hi fun f => decide (R.OKAt D f)

theorem ok_of_checkIn {lo hi : ℕ} (h : R.checkIn D lo hi = true) :
    ∀ f, lo ≤ f → f < hi → R.OKAt D f := forall_of_allIn h

end RankTables

namespace Tables

variable {D : Tables}

/-- **The number of logical qubits of a table color code**: `n - 2 (nv - 2)`,
given a peeling order on the vertices. -/
theorem finrank_H1 (hD : D.Valid) {R : RankTables} (hR : R.Valid D) (hn : 0 < D.n) :
    Module.finrank (ZMod 2) (toTriangulation hD).homologicalCode.H1 =
      D.n - 2 * (D.nv - 2) := by
  have : Nonempty (toTriangulation hD).Q := ⟨(⟨0, hn⟩ : Fin D.n)⟩
  have hnum : ∀ f : Fin D.nv, R.pos f ≠ 0 →
      R.piv f < D.n ∧ D.col f < 3 ∧ D.vtx (D.col f) (R.piv f) = f ∧ R.inv (R.pos f) = f ∧
      (0 ≠ D.col f → R.pos (D.vtx 0 (R.piv f)) < R.pos f) ∧
      (1 ≠ D.col f → R.pos (D.vtx 1 (R.piv f)) < R.pos f) ∧
      (2 ≠ D.col f → R.pos (D.vtx 2 (R.piv f)) < R.pos f) := fun f hf =>
    (hR f f.2).elim (fun h => absurd h.1 hf) fun h => h.2
  have key := (toTriangulation hD).finrank_H1_eq (fun f : Fin D.nv => R.pos f)
    (fun f : Fin D.nv => (⟨R.piv f % D.n, Nat.mod_lt _ hn⟩ : Fin D.n))
    (fun (f g : Fin D.nv) hf hfg => by
      have hg : R.pos g ≠ 0 := fun h => hf (hfg.trans h)
      apply Fin.ext
      rw [← (hnum f hf).2.2.2.1, ← (hnum g hg).2.2.2.1]
      exact congrArg R.inv hfg)
    (fun (f : Fin D.nv) hf => by
      obtain ⟨h1, h2, h3, -, h5, h6, h7⟩ := hnum f hf
      have hcol : ((toTriangulation hD).col f).val = D.col f := Nat.mod_eq_of_lt h2
      refine ⟨Fin.ext ?_, fun c hc => ?_⟩
      · change D.vtx ((toTriangulation hD).col f).val (R.piv f % D.n) = f.val
        rw [hcol, Nat.mod_eq_of_lt h1, h3]
      · have hc' : c.val ≠ D.col f := fun h => hc (Fin.ext (h.trans hcol.symm))
        change R.pos (D.vtx c.val (R.piv f % D.n)) < R.pos f
        rw [Nat.mod_eq_of_lt h1]
        fin_cases c
        · exact h5 hc'
        · exact h6 hc'
        · exact h7 hc')
    (by
      have hsplit := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin D.nv))) (fun f => R.pos f ≠ 0)
      have hzero : (Finset.univ.filter fun f : Fin D.nv => ¬ R.pos f ≠ 0).card ≤ 2 := by
        refine (Finset.card_le_card_of_injOn (t := ({R.z1, R.z2} : Finset ℕ)) Fin.val
          (fun f hf => ?_) Fin.val_injective.injOn).trans Finset.card_le_two
        have hf0 : R.pos f = 0 := not_not.1 (Finset.mem_filter.1 hf).2
        rcases hR f f.2 with h | h
        · simpa using h.2
        · exact absurd hf0 h.1
      rw [Finset.card_univ, Fintype.card_fin] at hsplit
      have h3 : D.nv ≤ (Finset.univ.filter fun f : Fin D.nv => R.pos f ≠ 0).card + 2 := by
        omega
      change Fintype.card (Fin D.nv) ≤ _
      rw [Fintype.card_fin]
      exact h3)
  rw [key]
  change D.n - 2 * (Fintype.card (Fin D.nv) - 2) = _
  rw [Fintype.card_fin]

end Tables

end Quantum.Stabilizer.ColorSurface
