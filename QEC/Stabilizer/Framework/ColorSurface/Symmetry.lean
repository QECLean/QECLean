module

public import QEC.Stabilizer.Framework.ColorSurface.Distance

/-!
# Automorphisms of a colored triangulation

An automorphism is a permutation of the triangles that commutes with the three
gluings `nb c` (`IsAut`). Since the vertices are recovered from the gluings
(`link_connected`), an automorphism maps the star of a vertex onto the star of
a vertex of the same color (`IsAut.vtx_eq_iff`).

Composing a chain with an automorphism preserves everything the distance
theorems talk about: zero syndrome, the restricted cycles and boundaries of
every color, and the weights (`IsAut.comp_mem_cycles_iff`,
`IsAut.comp_mem_resCycles_iff`, `IsAut.comp_mem_resBoundaries_iff`,
`IsAut.chainWeight_comp`, `IsAut.resWeight_comp`).

`exists_isAut_base` is the orbit certificate: given automorphisms `gens` and a
rank function which one of them decreases at every triangle outside a set
`B`, every triangle can be moved into `B`. Then every chain with nonzero
restriction can be moved so that its restriction meets `B`
(`exists_isAut_res_ne_zero`), which is what lets a search for short cycles
start from a few base edges only.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

namespace ColorTriangulation

variable (T : ColorTriangulation)

/-- An automorphism of the triangulation: a permutation of the triangles that
commutes with the three gluings. -/
def IsAut (φ : Equiv.Perm T.Q) : Prop := ∀ c q, φ (T.nb c q) = T.nb c (φ q)

variable {T}

namespace IsAut

variable {φ ψ : Equiv.Perm T.Q}

theorem refl : T.IsAut (Equiv.refl T.Q) := fun _ _ => rfl

/-- The composition of two automorphisms, `ψ` first. -/
theorem trans (hψ : T.IsAut ψ) (hφ : T.IsAut φ) : T.IsAut (ψ.trans φ) := fun c q => by
  simp only [Equiv.trans_apply, hψ c q, hφ c]

theorem symm (hφ : T.IsAut φ) : T.IsAut φ.symm := fun c q =>
  φ.injective (by rw [Equiv.apply_symm_apply, hφ, Equiv.apply_symm_apply])

/-- An automorphism maps triangles around one vertex to triangles around one
vertex. -/
theorem vtx_eq (hφ : T.IsAut φ) {c : Fin 3} {q q' : T.Q} (h : T.vtx c q = T.vtx c q') :
    T.vtx c (φ q) = T.vtx c (φ q') := by
  have hpath := T.link_connected c q q' h
  clear h
  induction hpath with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨a, ha, rfl⟩ := hstep
    rw [ih, hφ, T.vtx_nb c a ha.symm]

theorem vtx_eq_iff (hφ : T.IsAut φ) {c : Fin 3} {q q' : T.Q} :
    T.vtx c (φ q) = T.vtx c (φ q') ↔ T.vtx c q = T.vtx c q' :=
  ⟨fun h => by simpa using hφ.symm.vtx_eq h, hφ.vtx_eq⟩

theorem comp_mem_sym (hφ : T.IsAut φ) {c : Fin 3} {x : T.Q → ZMod 2} (hx : x ∈ T.sym c) :
    x ∘ φ ∈ T.sym c :=
  mem_sym_iff.2 fun q => by simp only [Function.comp_apply, hφ c q, mem_sym_iff.1 hx]

theorem comp_mem_chk (hφ : T.IsAut φ) {c : Fin 3} {x : T.Q → ZMod 2} (hx : x ∈ T.chk c) :
    x ∘ φ ∈ T.chk c :=
  mem_chk_iff.2 fun _ _ h => mem_chk_iff.1 hx _ _ (hφ.vtx_eq h)

theorem comp_mem_resBoundaries (hφ : T.IsAut φ) {c : Fin 3} {x : T.Q → ZMod 2}
    (hx : x ∈ T.resBoundaries c) : x ∘ φ ∈ T.resBoundaries c := by
  obtain ⟨k, hk, s, hs, rfl⟩ := Submodule.mem_sup.1 hx
  exact Submodule.mem_sup.2 ⟨k ∘ φ, hφ.comp_mem_chk hk, s ∘ φ, hφ.comp_mem_sym hs, rfl⟩

theorem comp_mem_resBoundaries_iff (hφ : T.IsAut φ) {c : Fin 3} {x : T.Q → ZMod 2} :
    x ∘ φ ∈ T.resBoundaries c ↔ x ∈ T.resBoundaries c :=
  ⟨fun h => by
    have := hφ.symm.comp_mem_resBoundaries h
    rwa [Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id] at this,
    hφ.comp_mem_resBoundaries⟩

/-- The syndrome of `x ∘ φ` at a vertex is the syndrome of `x` at the image
vertex. -/
theorem push_comp_eq_zero (hφ : T.IsAut φ) {c : Fin 3} {x : T.Q → ZMod 2}
    (hx : T.push c x = 0) : T.push c (x ∘ φ) = 0 := by
  funext f
  rw [push_apply, Pi.zero_apply]
  by_cases hf : ∃ q0, T.vtx c q0 = f
  · obtain ⟨q0, rfl⟩ := hf
    have := congrFun hx (T.vtx c (φ q0))
    rw [push_apply, Pi.zero_apply, ← Equiv.sum_comp φ] at this
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) this
    simp only [Function.comp_apply, hφ.vtx_eq_iff]
  · exact Finset.sum_eq_zero fun q _ => ite_eq_right fun h => hf ⟨q, h⟩

theorem comp_mem_cycles (hφ : T.IsAut φ) {x : T.Q → ZMod 2}
    (hx : x ∈ T.homologicalCode.cycles) : x ∘ φ ∈ T.homologicalCode.cycles :=
  mem_cycles_iff_forall_push.2 fun c => hφ.push_comp_eq_zero (mem_cycles_iff_forall_push.1 hx c)

theorem comp_mem_resCycles (hφ : T.IsAut φ) {c : Fin 3} {x : T.Q → ZMod 2}
    (hx : x ∈ T.resCycles c) : x ∘ φ ∈ T.resCycles c :=
  fun a ha => hφ.push_comp_eq_zero (hx a ha)

/-- Composing with an automorphism preserves the weight. -/
theorem chainWeight_comp (φ : Equiv.Perm T.Q) (x : T.Q → ZMod 2) :
    T.homologicalCode.chainWeight (x ∘ φ) = T.homologicalCode.chainWeight x :=
  Finset.card_equiv φ fun q => by
    simp [HomologicalCode.chainSupport]

/-- Composing with an automorphism preserves the number of edges of the
restriction. -/
theorem resWeight_comp (hφ : T.IsAut φ) (c : Fin 3) (x : T.Q → ZMod 2) :
    T.resWeight c (x ∘ φ) = T.resWeight c x :=
  Finset.card_equiv φ fun q => by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply, hφ c q]

end IsAut

/-- **Orbit certificate.** If at every triangle outside `B` one of the given
automorphisms decreases the rank, every triangle can be moved into `B` by an
automorphism. -/
theorem exists_isAut_base (gens : List (Equiv.Perm T.Q)) (hgens : ∀ φ ∈ gens, T.IsAut φ)
    (B : T.Q → Prop) (rank : T.Q → ℕ)
    (h : ∀ q, B q ∨ ∃ φ ∈ gens, rank (φ q) < rank q) (q : T.Q) :
    ∃ φ, T.IsAut φ ∧ B (φ q) := by
  induction hn : rank q using Nat.strong_induction_on generalizing q with
  | _ n ih =>
    rcases h q with hB | ⟨φ, hφ, hlt⟩
    · exact ⟨Equiv.refl _, IsAut.refl, hB⟩
    · obtain ⟨ψ, hψ, hB⟩ := ih (rank (φ q)) (hn ▸ hlt) (φ q) rfl
      exact ⟨φ.trans ψ, (hgens φ hφ).trans hψ, hB⟩

/-- A chain with nonzero restriction to `c` can be moved by an automorphism so
that its restriction contains a dart of `B`. -/
theorem exists_isAut_res_ne_zero {B : T.Q → Prop} (hB : ∀ q, ∃ φ, T.IsAut φ ∧ B (φ q))
    {c : Fin 3} {x : T.Q → ZMod 2} (hx : T.res c x ≠ 0) :
    ∃ ψ, T.IsAut ψ ∧ ∃ q0, B q0 ∧ T.res c (x ∘ ψ) q0 ≠ 0 := by
  obtain ⟨q, hq⟩ := Function.ne_iff.1 hx
  obtain ⟨φ, hφ, hBq⟩ := hB q
  refine ⟨φ.symm, hφ.symm, φ q, hBq, ?_⟩
  have hq' : T.res c x q ≠ 0 := hq
  simpa only [res_apply, Function.comp_apply, hφ.symm (c := c), Equiv.symm_apply_apply] using hq'

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
