module

public import QEC.Stabilizer.Framework.ColorSurface.Rank
public import QEC.Stabilizer.Framework.ColorSurface.Subdivision

/-!
# The number of logical qubits of a connected triangulation

On a connected triangulation every relation between the checks is one of the
four combinations of the three color classes: a relation `l` satisfies
`l (vtx 0 q) + l (vtx 1 q) + l (vtx 2 q) = 0` at every triangle `q`, and two
adjacent triangles share two vertices, so `l (vtx a q)` does not depend on `q`.
Hence the kernel of the check combinations has dimension two
(`finrank_ker_checkCombination_le_two`) and the color code has
`n - 2 (nv - 2)` logical qubits (`finrank_H1_eq_of_connected`), with no
certificate beyond connectivity.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological StabilizerGroup

namespace ColorTriangulation

variable (T : ColorTriangulation)

/-- A relation between the checks takes the same value on the vertices of one
color of two adjacent triangles. -/
theorem ker_checkCombination_nb {l : T.V → ZMod 2}
    (hl : l ∈ LinearMap.ker (SelfDual.checkCombination T.check)) (a c : Fin 3) (q : T.Q) :
    l (T.vtx a (T.nb c q)) = l (T.vtx a q) := by
  have hsum : ∀ q, ∑ x : Fin 3, l (T.vtx x q) = 0 := fun q => by
    have h := congrFun (LinearMap.mem_ker.1 hl) q
    rw [checkCombination_eq_sum_pull, Finset.sum_apply] at h
    simpa only [pull_apply, Pi.zero_apply] using h
  by_cases hac : a = c
  · subst hac
    obtain ⟨b, hba, -⟩ := exists_ne_ne a a
    obtain ⟨d, hda, hdb⟩ := exists_ne_ne a b
    have h1 := hsum q
    have h2 := hsum (T.nb a q)
    rw [sum_three hba.symm hda.symm hdb.symm] at h1 h2
    rw [T.vtx_nb b a hba, T.vtx_nb d a hda] at h2
    linear_combination h2 - h1
  · exact congrArg l (T.vtx_nb a c hac q)

/-- On a connected triangulation a relation between the checks is determined
by its values on the vertices of one triangle. -/
theorem ker_checkCombination_const (hconn : T.GemConnected) {l : T.V → ZMod 2}
    (hl : l ∈ LinearMap.ker (SelfDual.checkCombination T.check)) (a : Fin 3) (p q : T.Q) :
    l (T.vtx a q) = l (T.vtx a p) := by
  have h := hconn p q
  induction h with
  | refl => rfl
  | @tail r _ _ hs ih =>
    obtain ⟨c, rfl⟩ := hs
    rw [T.ker_checkCombination_nb hl, ih]

/-- **The checks of a connected triangulation satisfy only two independent
relations.** -/
theorem finrank_ker_checkCombination_le_two [Nonempty T.Q] (hconn : T.GemConnected)
    (hsurj : T.VtxSurjective) :
    Module.finrank (ZMod 2) (LinearMap.ker (SelfDual.checkCombination T.check)) ≤ 2 := by
  obtain ⟨q0⟩ := ‹Nonempty T.Q›
  let Φ : LinearMap.ker (SelfDual.checkCombination T.check) →ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
    { toFun := fun l i => l.1 (T.vtx (Fin.castSucc i) q0)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hinj : Function.Injective Φ := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro l hl
    have h0 : l.1 (T.vtx 0 q0) = 0 := congrFun hl 0
    have h1 : l.1 (T.vtx 1 q0) = 0 := congrFun hl 1
    have hsum : ∑ x : Fin 3, l.1 (T.vtx x q0) = 0 := by
      have h := congrFun (LinearMap.mem_ker.1 l.2) q0
      rw [checkCombination_eq_sum_pull, Finset.sum_apply] at h
      simpa only [pull_apply, Pi.zero_apply] using h
    rw [Fin.sum_univ_three, h0, h1, zero_add, zero_add] at hsum
    have hall : ∀ a : Fin 3, l.1 (T.vtx a q0) = 0 := fun a => by
      fin_cases a
      · exact h0
      · exact h1
      · exact hsum
    apply Subtype.ext
    funext v
    obtain ⟨a, q, rfl⟩ := hsurj v
    exact (T.ker_checkCombination_const hconn l.2 a q0 q).trans (hall a)
  have h := LinearMap.finrank_le_finrank_of_injective hinj
  rwa [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at h

/-- **The number of logical qubits of a connected triangulation**: the color
code of a connected triangulation with `n` triangles and `nv` vertices, each a
vertex of some triangle, has `n - 2 (nv - 2)` logical qubits. -/
theorem finrank_H1_eq_of_connected [Nonempty T.Q] (hconn : T.GemConnected)
    (hsurj : T.VtxSurjective) :
    Module.finrank (ZMod 2) T.homologicalCode.H1 =
      T.numQubits - 2 * (Fintype.card T.V - 2) := by
  have hk2 := T.finrank_ker_checkCombination_le_two hconn hsurj
  have hker := T.two_le_finrank_ker_checkCombination
  have hrn := LinearMap.finrank_range_add_finrank_ker (SelfDual.checkCombination T.check)
  rw [Module.finrank_fintype_fun_eq_card] at hrn
  have hH := T.homologicalCode.finrank_H1_eq_cycles_sub_boundaries
  have hcyc := T.homologicalCode.rank_nullity_boundary1
  have hC1 : Module.finrank (ZMod 2) (T.homologicalCode.C1 → ZMod 2) = T.numQubits :=
    T.homologicalCode.finrank_C1.trans T.card_Q
  have hsyn : Module.finrank (ZMod 2) (LinearMap.range T.homologicalCode.boundary1) =
      Module.finrank (ZMod 2) (LinearMap.range (SelfDual.checkCombination T.check)) :=
    SelfDual.finrank_syndrome_eq_finrank_checkCombination T.check
  have hbd : Module.finrank (ZMod 2) T.homologicalCode.boundaries =
      Module.finrank (ZMod 2) (LinearMap.range (SelfDual.checkCombination T.check)) := rfl
  omega

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
