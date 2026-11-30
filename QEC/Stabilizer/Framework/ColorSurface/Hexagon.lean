module

public import QEC.Stabilizer.Framework.ColorSurface.Distance

/-!
# The distance when one color has only hexagonal faces

Let `a`, `b`, `c` be the three colors and suppose that every vertex of color
`b` has exactly six triangles around it (`Hexagonal a c`: the rotation
`nb a ∘ nb c` about such a vertex has order three). In the dual tiling, every
face of color `b` is a hexagon.

A vertex of color `b` then has degree three in the restricted lattice `R_c`,
so a cycle of `R_c` uses none or two of its three edges, and two `c`-edges at
a hexagon always share a vertex of color `c`. Choosing, on every edge of the
cycle, the dart next to the other edge at each hexagon gives a zero-syndrome
chain with one dart per edge of the cycle (`exists_string_of_resCycle`): the
cycle is completed at no cost. Hence the least weight `D_c` of a zero-syndrome
chain with nontrivial restriction to `c` is the systole of `R_c`, the same
holds for `a`, and by `hasCodeDistance_min`

    d = min (sys R_a) (sys R_c)

(`hasCodeDistance_of_hexagonal`). The completed chain contains both darts or
neither of every `a`-edge: the minimum is attained by a string of the shrunk
lattice `S_a`, so this is also the string bound.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological StabilizerGroup

namespace ColorTriangulation

variable (T : ColorTriangulation)

/-- Crossing the sides of one color is injective. -/
theorem nb_injective (c : Fin 3) : Function.Injective (T.nb c) :=
  Function.Involutive.injective (T.nb_nb c)

/-- Every vertex of the color other than `a` and `c` has exactly six triangles
around it: turning around it by `nb a ∘ nb c` three times is the identity, and
one turn is not. -/
def Hexagonal (a c : Fin 3) : Prop :=
  (∀ q, T.nb a (T.nb c (T.nb a (T.nb c (T.nb a (T.nb c q))))) = q) ∧
    ∀ q, T.nb a q ≠ T.nb c q

variable {T}

namespace Hexagonal

variable {a c : Fin 3}

/-- The braid relation at a hexagon. -/
theorem braid (h : T.Hexagonal a c) (q : T.Q) :
    T.nb a (T.nb c (T.nb a q)) = T.nb c (T.nb a (T.nb c q)) := by
  simpa only [T.nb_nb] using h.1 (T.nb c (T.nb a (T.nb c q)))

/-- Being hexagonal does not depend on the order of the two other colors. -/
theorem symm (h : T.Hexagonal a c) : T.Hexagonal c a := by
  refine ⟨fun q => ?_, fun q => (h.2 q).symm⟩
  have := h.1 (T.nb c (T.nb a (T.nb c (T.nb a (T.nb c (T.nb a q))))))
  simpa only [T.nb_nb] using this.symm

end Hexagonal

variable (T)

/-- The six triangles around the vertex of the hexagonal color of `q`. -/
def hexList (a c : Fin 3) (q : T.Q) : List T.Q :=
  [q, T.nb c q, T.nb a q, T.nb c (T.nb a q), T.nb a (T.nb c q), T.nb c (T.nb a (T.nb c q))]

variable {T}

/-- The six triangles around a hexagonal vertex are distinct. -/
theorem hexList_nodup {a c : Fin 3} (h : T.Hexagonal a c) (q : T.Q) :
    (T.hexList a c q).Nodup := by
  have h03 : q ≠ T.nb c (T.nb a q) := fun e =>
    h.2 q ((congrArg (T.nb c) e).trans (T.nb_nb c _)).symm
  have h04 : q ≠ T.nb a (T.nb c q) := fun e =>
    h.2 q ((congrArg (T.nb a) e).trans (T.nb_nb a _))
  have h05 : q ≠ T.nb c (T.nb a (T.nb c q)) := fun e =>
    T.nb_ne a _ ((congrArg (T.nb c) e).trans (T.nb_nb c _)).symm
  have h34 : T.nb c (T.nb a q) ≠ T.nb a (T.nb c q) := fun e => by
    have h1 : q = T.nb a (T.nb c (T.nb a (T.nb c q))) := by
      have := congrArg (fun z => T.nb a (T.nb c z)) e
      simpa only [T.nb_nb] using this
    have h2 := h.1 q
    rw [← h1] at h2
    exact h04 h2.symm
  simp only [hexList, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    List.nodup_nil, and_true, not_false_eq_true]
  exact ⟨⟨(T.nb_ne c q).symm, (T.nb_ne a q).symm, h03, h04, h05⟩,
    ⟨(h.2 q).symm, fun e => T.nb_ne a q (T.nb_injective c e).symm, (T.nb_ne a _).symm,
      fun e => h04 (T.nb_injective c e)⟩,
    ⟨(T.nb_ne c _).symm, fun e => T.nb_ne c q (T.nb_injective a e).symm,
      fun e => h03 (T.nb_injective a (e.trans (h.braid q).symm))⟩,
    ⟨h34, fun e => T.nb_ne c q (T.nb_injective a (T.nb_injective c e)).symm⟩,
    (T.nb_ne c _).symm⟩

/-- The six triangles of `hexList` are exactly the triangles around the vertex
of the hexagonal color. -/
theorem mem_hexList_iff {a b c : Fin 3} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (h : T.Hexagonal a c) (q q' : T.Q) :
    q' ∈ T.hexList a c q ↔ T.vtx b q' = T.vtx b q := by
  have hva := T.vtx_nb b a hab.symm
  have hvc := T.vtx_nb b c hcb.symm
  refine ⟨fun hq => ?_, fun hq => ?_⟩
  · simp only [hexList, List.mem_cons, List.not_mem_nil, or_false] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [hva, hvc]
  · have hpath := T.link_connected b q q' hq.symm
    clear hq
    induction hpath with
    | refl => simp [hexList]
    | tail _ hstep ih =>
      obtain ⟨a', ha', rfl⟩ := hstep
      simp only [hexList, List.mem_cons, List.not_mem_nil, or_false] at ih ⊢
      obtain rfl | rfl := eq_or_eq_of_ne hab hcb hac ha'
      · rcases ih with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [T.nb_nb, h.braid, true_or, or_true]
      · rcases ih with rfl | rfl | rfl | rfl | rfl | rfl <;>
          simp only [T.nb_nb, true_or, or_true]

/-- The syndrome at a hexagonal vertex is the sum over its six triangles. -/
theorem push_vtx_eq_sum_hexList {a b c : Fin 3} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (h : T.Hexagonal a c) (x : T.Q → ZMod 2) (q : T.Q) :
    T.push b x (T.vtx b q) = ((T.hexList a c q).map x).sum := by
  rw [← List.sum_toFinset _ (hexList_nodup h q), push_apply, ← Finset.sum_filter]
  exact Finset.sum_congr (by ext q'; simp [mem_hexList_iff hab hcb hac h]) fun _ _ => rfl

/-- At a hexagonal vertex, the restriction of a chain whose restriction is a
cycle uses an even number of the three `c`-edges. -/
theorem res_add_res_add_res_eq_zero {a b c : Fin 3} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (h : T.Hexagonal a c) {x : T.Q → ZMod 2} (hx : x ∈ T.resCycles c) (q : T.Q) :
    T.res c x q + T.res c x (T.nb a q) + T.res c x (T.nb a (T.nb c q)) = 0 := by
  have hp := congrFun (hx b hcb.symm) (T.vtx b q)
  rw [push_vtx_eq_sum_hexList hab hcb hac h] at hp
  simp only [hexList, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero,
    Pi.zero_apply] at hp
  simp only [res_apply]
  rw [← hp]
  ring

variable (T)

/-- The completion of a restricted cycle at the hexagons: the darts of the
restriction whose neighbor across the `a`-side is also on the restriction. -/
def hexCompletion (a c : Fin 3) (x : T.Q → ZMod 2) : T.Q → ZMod 2 :=
  fun q => T.res c x q * T.res c x (T.nb a q)

variable {T}

/-- **Completion at no cost.** If every vertex of the third color is
hexagonal, a chain `x` whose restriction to `c` is a cycle of `R_c` can be
replaced by a zero-syndrome chain `y` with the same restriction and one dart
per edge of it. Moreover `y` is a string of the shrunk lattice `S_a`. -/
theorem exists_string_of_resCycle {a b c : Fin 3} (hab : a ≠ b) (hcb : c ≠ b) (hac : a ≠ c)
    (h : T.Hexagonal a c) {x : T.Q → ZMod 2} (hx : x ∈ T.resCycles c) :
    ∃ y : T.Q → ZMod 2, y ∈ T.homologicalCode.cycles ∧ y ∈ T.sym a ∧
      T.res c y = T.res c x ∧ T.homologicalCode.chainWeight y = T.resWeight c x := by
  have hsq : ∀ u : ZMod 2, u * u = u := by decide
  have hsym : ∀ q, T.res c x (T.nb c q) = T.res c x q := fun q => by
    simp only [res_apply, T.nb_nb, add_comm]
  have hthree := res_add_res_add_res_eq_zero hab hcb hac h hx
  have hres : T.res c (T.hexCompletion a c x) = T.res c x := funext fun q => by
    have h3 := hthree q
    rw [res_apply]
    unfold hexCompletion
    rw [hsym, ← mul_add]
    have : T.res c x (T.nb a q) + T.res c x (T.nb a (T.nb c q)) = T.res c x q := by
      rw [← sub_eq_zero, CharTwo.sub_eq_add, add_comm, ← add_assoc]
      exact h3
    rw [this, hsq]
  have hsyma : T.hexCompletion a c x ∈ T.sym a := mem_sym_iff.2 fun q => by
    unfold hexCompletion
    rw [T.nb_nb, mul_comm]
  have hdiff : T.hexCompletion a c x - x ∈ T.sym c :=
    LinearMap.mem_ker.2 (by rw [map_sub, hres, sub_self])
  have hcyc : T.hexCompletion a c x ∈ T.homologicalCode.cycles := by
    refine (mem_cycles_iff c).2 ⟨fun a' ha' => ?_,
      LinearMap.mem_ker.1 (T.sym_le_ker_push hac.symm hsyma)⟩
    have := LinearMap.mem_ker.1 (T.sym_le_ker_push ha' hdiff)
    rwa [map_sub, hx a' ha', sub_zero] at this
  refine ⟨_, hcyc, hsyma, hres, ?_⟩
  have hfull : T.fullWeight c (T.hexCompletion a c x) = 0 := by
    refine Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun q _ hq => ?_)
    have h3 := hthree q
    unfold hexCompletion at hq
    rw [hsym] at hq
    obtain ⟨h1, h2⟩ := hq
    have e1 := zmod2_ne_zero_iff.1 (left_ne_zero_of_mul h1)
    have e2 := zmod2_ne_zero_iff.1 (right_ne_zero_of_mul h1)
    have e3 := zmod2_ne_zero_iff.1 (right_ne_zero_of_mul h2)
    rw [e1, e2, e3] at h3
    exact absurd h3 (by decide)
  have hrw : T.resWeight c (T.hexCompletion a c x) = T.resWeight c x := by
    have h1 := T.card_support_res c (T.hexCompletion a c x)
    rw [hres, T.card_support_res c x] at h1
    omega
  rw [T.chainWeight_eq_resWeight_add_fullWeight c, hfull, hrw, add_zero]

/-- If every vertex of the third color is hexagonal, the least weight of a
zero-syndrome chain with nontrivial restriction to `c` is the systole of the
restricted lattice `R_c`. -/
theorem isLeast_chainWeight_of_hexagonal {a b c : Fin 3} (hab : a ≠ b) (hcb : c ≠ b)
    (hac : a ≠ c) (h : T.Hexagonal a c) {s : ℕ}
    (hs : IsLeast {w | ∃ x ∈ T.resCycles c, x ∉ T.resBoundaries c ∧ T.resWeight c x = w} s) :
    IsLeast {w | ∃ x ∈ T.homologicalCode.cycles, x ∉ T.resBoundaries c ∧
      T.homologicalCode.chainWeight x = w} s := by
  refine ⟨?_, ?_⟩
  · obtain ⟨x, hx, hnb, rfl⟩ := hs.1
    obtain ⟨y, hy, -, hres, hw⟩ := exists_string_of_resCycle hab hcb hac h hx
    refine ⟨y, hy, fun hyb => hnb ?_, hw⟩
    have hd : x - y ∈ T.sym c := LinearMap.mem_ker.2 (by rw [map_sub, hres, sub_self])
    have := add_mem (le_sup_right (a := T.chk c) hd) hyb
    rwa [sub_add_cancel] at this
  · rintro w ⟨x, hx, hnb, rfl⟩
    exact T.le_chainWeight_of_restricted_systole
      (fun y hy hyb => hs.2 ⟨y, hy, hyb, rfl⟩) x hx hnb

/-- **The closed formula.** If every face of one color of the tiling is a
hexagon, the distance of the color code is the smaller of the systoles of the
restricted lattices of the other two colors. -/
theorem hasCodeDistance_of_hexagonal {a b c : Fin 3} (hab : a ≠ b) (hcb : c ≠ b)
    (hac : a ≠ c) (h : T.Hexagonal a c) {sa sc : ℕ}
    (ha : IsLeast {w | ∃ x ∈ T.resCycles a, x ∉ T.resBoundaries a ∧ T.resWeight a x = w} sa)
    (hc : IsLeast {w | ∃ x ∈ T.resCycles c, x ∉ T.resBoundaries c ∧ T.resWeight c x = w} sc) :
    HasCodeDistance T.stabilizerCode (min sa sc) :=
  T.hasCodeDistance_min hac
    (isLeast_chainWeight_of_hexagonal hcb hab hac.symm h.symm ha)
    (isLeast_chainWeight_of_hexagonal hab hcb hac h hc)

/-- The color code of a triangulation in which every face of one color is a
hexagon, with its distance: the smaller of the two restricted systoles of the
other colors. -/
noncomputable def stabilizerCodeWithDistanceOfHexagonal {a b c : Fin 3} (hab : a ≠ b)
    (hcb : c ≠ b) (hac : a ≠ c) (h : T.Hexagonal a c) {sa sc : ℕ}
    (ha : IsLeast {w | ∃ x ∈ T.resCycles a, x ∉ T.resBoundaries a ∧ T.resWeight a x = w} sa)
    (hc : IsLeast {w | ∃ x ∈ T.resCycles c, x ∉ T.resBoundaries c ∧ T.resWeight c x = w} sc) :
    StabilizerCodeWithDistance T.numQubits (Module.finrank (ZMod 2) T.homologicalCode.H1)
      (min sa sc) where
  toStabilizerCode := T.stabilizerCode
  hasDistance := hasCodeDistance_of_hexagonal hab hcb hac h ha hc

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
