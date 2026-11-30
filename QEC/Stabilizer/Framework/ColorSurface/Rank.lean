module

public import QEC.Stabilizer.Framework.ColorSurface.Restriction
public import QEC.Stabilizer.Framework.Homological.SelfDualLogical

/-!
# The number of logical qubits of a color code on a surface

On a connected triangulated surface with `nv` vertices and `n` triangles the
checks of the color code have rank `nv - 2`, so the code encodes
`n - 2 (nv - 2)` logical qubits.

* The rank is at most `nv - 2`: every triangle has exactly one vertex of each
  color, so the checks of each color sum to the all-ones chain, which gives two
  independent relations (`two_le_finrank_ker_checkCombination`).
* The rank is at least `nv - 2` given a *peeling order*: a numbering `pos` of
  all vertices but two such that every numbered vertex `f` has a triangle
  `piv f` whose other two vertices are unnumbered or numbered before `f`. The
  checks of the numbered vertices are then triangular with respect to the
  triangles `piv f`, hence independent
  (`card_sub_two_le_finrank_range_checkCombination`). On a connected surface
  such an order is found by growing a region triangle by triangle.

`finrank_H1_eq` combines the two, and `stabilizerCodeOfFinrank` restates the
color code with a given number of logical qubits.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological StabilizerGroup

namespace ColorTriangulation

variable (T : ColorTriangulation)

/-- The vertices of one color. -/
def colorClass (c : Fin 3) : T.V → ZMod 2 := fun f => if T.col f = c then 1 else 0

/-- The checks of one color sum to the all-ones chain. -/
theorem checkCombination_colorClass (c : Fin 3) :
    SelfDual.checkCombination T.check (T.colorClass c) = fun _ => 1 :=
  (T.pull_eq_checkCombination c fun _ => 1).symm

/-- The checks satisfy two independent relations: the three colors have the
same sum. -/
theorem two_le_finrank_ker_checkCombination [Nonempty T.Q] :
    2 ≤ Module.finrank (ZMod 2) (LinearMap.ker (SelfDual.checkCombination T.check)) := by
  obtain ⟨q⟩ := ‹Nonempty T.Q›
  set u : T.V → ZMod 2 := T.colorClass 0 + T.colorClass 1 with hu
  set v : T.V → ZMod 2 := T.colorClass 0 + T.colorClass 2 with hv
  have hmem : ∀ a b : Fin 3, T.colorClass a + T.colorClass b ∈
      LinearMap.ker (SelfDual.checkCombination T.check) := fun a b => by
    rw [LinearMap.mem_ker, map_add, checkCombination_colorClass, checkCombination_colorClass]
    funext _
    exact CharTwo.add_self_eq_zero (1 : ZMod 2)
  have e1 : u (T.vtx 1 q) = 1 ∧ v (T.vtx 1 q) = 0 := by
    simp [hu, hv, colorClass, T.col_vtx]
  have e2 : u (T.vtx 2 q) = 0 ∧ v (T.vtx 2 q) = 1 := by
    simp [hu, hv, colorClass, T.col_vtx]
  have hli : LinearIndependent (ZMod 2) ![u, v] := by
    rw [LinearIndependent.pair_iff]
    intro s t hst
    have h1 := congrFun hst (T.vtx 1 q)
    have h2 := congrFun hst (T.vtx 2 q)
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
    rw [e1.1, e1.2] at h1
    rw [e2.1, e2.2] at h2
    exact ⟨by simpa using h1, by simpa using h2⟩
  have hspan : Submodule.span (ZMod 2) (Set.range ![u, v]) ≤
      LinearMap.ker (SelfDual.checkCombination T.check) := by
    rw [Submodule.span_le, Set.range_subset_iff, Fin.forall_fin_two]
    exact ⟨hmem 0 1, hmem 0 2⟩
  have := Submodule.finrank_mono hspan
  rwa [finrank_span_eq_card hli, Fintype.card_fin] at this

/-- **Independence from a peeling order.** If all vertices but at most two are
numbered by `pos` (nonzero, without repetition), and every numbered vertex `f`
has a triangle `piv f` whose other vertices are unnumbered or numbered before
`f`, then the checks have rank at least `nv - 2`. -/
theorem card_sub_two_le_finrank_range_checkCombination (pos : T.V → ℕ) (piv : T.V → T.Q)
    (hinj : ∀ f g, pos f ≠ 0 → pos f = pos g → f = g)
    (hpiv : ∀ f, pos f ≠ 0 → T.vtx (T.col f) (piv f) = f ∧
      ∀ c, c ≠ T.col f → pos (T.vtx c (piv f)) < pos f)
    (hcount : Fintype.card T.V ≤ (Finset.univ.filter fun f => pos f ≠ 0).card + 2) :
    Fintype.card T.V - 2 ≤
      Module.finrank (ZMod 2) (LinearMap.range (SelfDual.checkCombination T.check)) := by
  classical
  -- the checks of the numbered vertices
  let ι := {f : T.V // pos f ≠ 0}
  let L : (ι → ZMod 2) →ₗ[ZMod 2] (T.Q → ZMod 2) :=
    SelfDual.checkCombination fun i : ι => T.check i.1
  have hLinj : Function.Injective L := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro c hc
    refine eq_zero_of_sum_indicator_eq_zero
      (S := fun i : ι => Finset.univ.filter fun q => T.vtx (T.col i.1) q = i.1)
      (idx := fun q => Finset.univ.sup fun c : Fin 3 => pos (T.vtx c q))
      (key := fun i : ι => pos i.1)
      (fun i j h => Subtype.ext (hinj i.1 j.1 i.2 h)) (fun i => ?_) (fun i q hq => ?_)
      (fun q => ?_)
    · obtain ⟨h1, h2⟩ := hpiv i.1 i.2
      refine ⟨piv i.1, by simpa using h1, le_antisymm (Finset.sup_le fun c _ => ?_) ?_⟩
      · by_cases hc' : c = T.col i.1
        · rw [hc', h1]
        · exact (h2 c hc').le
      · have := Finset.le_sup (f := fun c : Fin 3 => pos (T.vtx c (piv i.1)))
          (Finset.mem_univ (T.col i.1))
        simpa only [h1] using this
    · have hq' : T.vtx (T.col i.1) q = i.1 := by simpa using hq
      have := Finset.le_sup (f := fun c : Fin 3 => pos (T.vtx c q)) (Finset.mem_univ (T.col i.1))
      simpa only [hq'] using this
    · have := congrFun hc q
      simp only [L, SelfDual.checkCombination_apply, Pi.zero_apply, check] at this
      simpa using this
  have hrange : LinearMap.range L ≤ LinearMap.range (SelfDual.checkCombination T.check) := by
    rintro _ ⟨c, rfl⟩
    refine ⟨fun f => if h : pos f ≠ 0 then c ⟨f, h⟩ else 0, funext fun q => ?_⟩
    simp only [L, SelfDual.checkCombination_apply]
    have h1 := Finset.sum_subtype (Finset.univ.filter fun f => pos f ≠ 0)
      (p := fun f => pos f ≠ 0) (F := inferInstance) (by simp)
      (fun f => (if h : pos f ≠ 0 then c ⟨f, h⟩ else 0) * T.check f q)
    have h2 : ∑ f, (if h : pos f ≠ 0 then c ⟨f, h⟩ else 0) * T.check f q =
        ∑ f ∈ Finset.univ.filter fun f => pos f ≠ 0,
          (if h : pos f ≠ 0 then c ⟨f, h⟩ else 0) * T.check f q := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun f _ => ?_
      by_cases h : pos f ≠ 0
      · simp [h]
      · simp [h]
    rw [h2, h1]
    exact Finset.sum_congr rfl fun i _ => by
      have := i.2
      simp [this]
  have hcard : Module.finrank (ZMod 2) (LinearMap.range L) =
      (Finset.univ.filter fun f => pos f ≠ 0).card := by
    rw [LinearMap.finrank_range_of_inj hLinj, Module.finrank_fintype_fun_eq_card,
      Fintype.card_subtype]
  have := Submodule.finrank_mono hrange
  omega

/-- **The number of logical qubits.** With a peeling order on the vertices,
the color code of a triangulation with `n` triangles and `nv` vertices has
`n - 2 (nv - 2)` logical qubits. -/
theorem finrank_H1_eq [Nonempty T.Q] (pos : T.V → ℕ) (piv : T.V → T.Q)
    (hinj : ∀ f g, pos f ≠ 0 → pos f = pos g → f = g)
    (hpiv : ∀ f, pos f ≠ 0 → T.vtx (T.col f) (piv f) = f ∧
      ∀ c, c ≠ T.col f → pos (T.vtx c (piv f)) < pos f)
    (hcount : Fintype.card T.V ≤ (Finset.univ.filter fun f => pos f ≠ 0).card + 2) :
    Module.finrank (ZMod 2) T.homologicalCode.H1 =
      T.numQubits - 2 * (Fintype.card T.V - 2) := by
  have hlow := T.card_sub_two_le_finrank_range_checkCombination pos piv hinj hpiv hcount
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

/-- The color code, stated with a given number `k` of logical qubits: the same
stabilizer group as `stabilizerCode`. -/
noncomputable def stabilizerCodeOfFinrank {k : ℕ}
    (hk : Module.finrank (ZMod 2) T.homologicalCode.H1 = k) : StabilizerCode T.numQubits k where
  toStabilizerGroup := T.stabilizerCode.toStabilizerGroup
  hk := hk ▸ T.stabilizerCode.hk
  card_eq := hk ▸ T.stabilizerCode.card_eq

/-- Restating the number of logical qubits does not change the distance. -/
theorem hasCodeDistance_stabilizerCodeOfFinrank {k d : ℕ}
    (hk : Module.finrank (ZMod 2) T.homologicalCode.H1 = k)
    (h : HasCodeDistance T.stabilizerCode d) :
    HasCodeDistance (T.stabilizerCodeOfFinrank hk) d := h

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
