module

public import QEC.Stabilizer.Framework.ColorSurface.Symmetry
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.TreeCotree

/-!
# The restricted lattice as a graph

The general theory represents a chain of the restricted lattice `R_c` by a
chain of triangles modulo `sym c`. A search over cycles needs the lattice as a
graph on a type of edges. An `EdgeSection T c E` names the `c`-edges by a type
`E`: `num q` is the edge of the dart `q`, and `dart e` is one chosen dart of
the edge `e`.

Given a section, `restricted a b σ` is the restricted lattice as a
`SurfaceGraph`: the edge `e` joins the vertices of colors `a` and `b` of its
darts, and has the two vertices of color `c` of its darts on its sides. The
dictionary with the general theory is

* `EdgeSection.chain`: the restriction of a chain of triangles, as a chain of
  edges; `EdgeSection.lift` is a right inverse;
* `bd_chain_eq_zero_iff`: the restriction is even iff the chain is in
  `resCycles c`;
* `mem_resBoundaries_iff`: the restriction is a boundary of faces iff the
  chain is in `resBoundaries c`;
* `resWeight_eq_card`: `resWeight` counts the edges of the restriction.

`Multigraph.two_lt_card_support` and `Multigraph.four_lt_card_support` bound
the size of a nonzero even chain in a bipartite graph without parallel edges,
and without cycles of length four.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

/-- In an even chain of a bipartite multigraph, every edge of the chain has
another edge of the chain at its left end. -/
theorem Multigraph.exists_ne_left_of_bd_eq_zero {V E : Type} [DecidableEq V] [Fintype E]
    (G : Multigraph V E) (hbip : ∀ e e', G.left e ≠ G.right e')
    {α : E → ZMod 2} (hα : G.bd α = 0) {e : E} (he : α e ≠ 0) :
    ∃ e₁, e₁ ≠ e ∧ α e₁ ≠ 0 ∧ G.left e₁ = G.left e := by
  classical
  by_contra hno
  have hb := congrFun hα (G.left e)
  rw [Multigraph.bd_apply, Finset.sum_eq_single e (fun e₁ _ hne => ?_)
    (fun h => absurd (Finset.mem_univ _) h)] at hb
  · rw [ite_eq_left rfl, ite_eq_right (hbip e e).symm, add_zero, mul_one] at hb
    exact he hb
  · rw [ite_eq_right (hbip e e₁).symm, add_zero]
    by_cases hl : G.left e₁ = G.left e
    · rw [not_not.1 fun h => hno ⟨e₁, hne, h, hl⟩, zero_mul]
    · rw [ite_eq_right hl, mul_zero]

/-- In an even chain of a bipartite multigraph, every edge of the chain has
another edge of the chain at its right end. -/
theorem Multigraph.exists_ne_right_of_bd_eq_zero {V E : Type} [DecidableEq V] [Fintype E]
    (G : Multigraph V E) (hbip : ∀ e e', G.left e ≠ G.right e')
    {α : E → ZMod 2} (hα : G.bd α = 0) {e : E} (he : α e ≠ 0) :
    ∃ e₂, e₂ ≠ e ∧ α e₂ ≠ 0 ∧ G.right e₂ = G.right e := by
  classical
  by_contra hno
  have hb := congrFun hα (G.right e)
  rw [Multigraph.bd_apply, Finset.sum_eq_single e (fun e₂ _ hne => ?_)
    (fun h => absurd (Finset.mem_univ _) h)] at hb
  · rw [ite_eq_left rfl, ite_eq_right (hbip e e), zero_add, mul_one] at hb
    exact he hb
  · rw [ite_eq_right (hbip e₂ e), zero_add]
    by_cases hr : G.right e₂ = G.right e
    · rw [not_not.1 fun h => hno ⟨e₂, hne, h, hr⟩, zero_mul]
    · rw [ite_eq_right hr, mul_zero]

/-- A nonzero even chain of a bipartite multigraph without parallel edges has
at least three edges. -/
theorem Multigraph.two_lt_card_support {V E : Type} [DecidableEq V] [Fintype E]
    (G : Multigraph V E) (hbip : ∀ e e', G.left e ≠ G.right e')
    (hpar : ∀ e e', G.left e = G.left e' → G.right e = G.right e' → e = e')
    {α : E → ZMod 2} (hα : G.bd α = 0) (h0 : α ≠ 0) :
    2 < (Finset.univ.filter fun e => α e ≠ 0).card := by
  classical
  obtain ⟨e, he⟩ := Function.ne_iff.1 h0
  have he' : α e ≠ 0 := he
  obtain ⟨e₁, hne₁, hα₁, hl⟩ := G.exists_ne_left_of_bd_eq_zero hbip hα he'
  obtain ⟨e₂, hne₂, hα₂, hr⟩ := G.exists_ne_right_of_bd_eq_zero hbip hα he'
  refine Finset.two_lt_card.2 ⟨e, by simpa using he', e₁, by simpa using hα₁, e₂,
    by simpa using hα₂, hne₁.symm, hne₂.symm, fun h => hne₁ ?_⟩
  exact hpar _ _ hl (h ▸ hr)

/-- A nonzero even chain of a bipartite multigraph without parallel edges and
without cycles of length four has at least five edges. The last hypothesis
says that four edges `u — v`, `u — v₁`, `u₂ — v`, `u₂ — v₁` never close up
into a square. -/
theorem Multigraph.four_lt_card_support {V E : Type} [DecidableEq V] [Fintype E]
    (G : Multigraph V E) (hbip : ∀ e e', G.left e ≠ G.right e')
    (hpar : ∀ e e', G.left e = G.left e' → G.right e = G.right e' → e = e')
    (hsq : ∀ e e₁ e₂ e₃, G.left e₁ = G.left e → G.right e₂ = G.right e →
      G.left e₃ = G.left e₂ → G.right e₃ = G.right e₁ → e₁ = e ∨ e₂ = e)
    {α : E → ZMod 2} (hα : G.bd α = 0) (h0 : α ≠ 0) :
    4 < (Finset.univ.filter fun e => α e ≠ 0).card := by
  classical
  obtain ⟨e, he⟩ := Function.ne_iff.1 h0
  have he' : α e ≠ 0 := he
  obtain ⟨e₁, hne₁, hα₁, hl₁⟩ := G.exists_ne_left_of_bd_eq_zero hbip hα he'
  obtain ⟨e₂, hne₂, hα₂, hr₂⟩ := G.exists_ne_right_of_bd_eq_zero hbip hα he'
  obtain ⟨e₃, hne₃, hα₃, hr₃⟩ := G.exists_ne_right_of_bd_eq_zero hbip hα hα₁
  obtain ⟨e₄, hne₄, hα₄, hl₄⟩ := G.exists_ne_left_of_bd_eq_zero hbip hα hα₂
  have hr1 : G.right e₁ ≠ G.right e := fun h => hne₁ (hpar _ _ hl₁ h)
  have hl2 : G.left e₂ ≠ G.left e := fun h => hne₂ (hpar _ _ h hr₂)
  have h12 : e₁ ≠ e₂ := fun h => hr1 (h ▸ hr₂)
  have h3e : e₃ ≠ e := fun h => hr1 (by rw [← hr₃, h])
  have h32 : e₃ ≠ e₂ := fun h => hr1 (by rw [← hr₃, h, hr₂])
  have h4e : e₄ ≠ e := fun h => hl2 (by rw [← hl₄, h])
  have h41 : e₄ ≠ e₁ := fun h => hl2 (by rw [← hl₄, h, hl₁])
  have h43 : e₄ ≠ e₃ := fun h =>
    (hsq e e₁ e₂ e₃ hl₁ hr₂ (h ▸ hl₄) hr₃).elim hne₁ hne₂
  have hsub : ({e, e₁, e₂, e₃, e₄} : Finset E) ⊆ Finset.univ.filter fun e => α e ≠ 0 := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rw [Finset.mem_filter]
    rcases hx with rfl | rfl | rfl | rfl | rfl
    exacts [⟨Finset.mem_univ _, he'⟩, ⟨Finset.mem_univ _, hα₁⟩, ⟨Finset.mem_univ _, hα₂⟩,
      ⟨Finset.mem_univ _, hα₃⟩, ⟨Finset.mem_univ _, hα₄⟩]
  have hcard : ({e, e₁, e₂, e₃, e₄} : Finset E).card = 5 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
    · simpa using h43.symm
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h32.symm, hne₄.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨h12, hne₃.symm, h41.symm⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      exact ⟨hne₁.symm, hne₂.symm, h3e.symm, h4e.symm⟩
  have := Finset.card_le_card hsub
  omega

/-- A naming of the `c`-edges of a triangulation by a type `E`, with a chosen
dart on every edge. -/
structure EdgeSection (T : ColorTriangulation) (c : Fin 3) (E : Type) where
  /-- The edge of a dart. -/
  num : T.Q → E
  /-- The chosen dart of an edge. -/
  dart : E → T.Q
  /-- The chosen dart of an edge lies on that edge. -/
  num_dart : ∀ e, num (dart e) = e
  /-- The two darts of an edge have the same edge. -/
  num_nb : ∀ q, num (T.nb c q) = num q
  /-- Only the two darts `q` and `nb c q` lie on the edge of `q`. -/
  dart_num : ∀ q, dart (num q) = q ∨ dart (num q) = T.nb c q

namespace EdgeSection

variable {T : ColorTriangulation} {c : Fin 3} {E : Type} (σ : EdgeSection T c E)

theorem eq_dart_or (q : T.Q) : q = σ.dart (σ.num q) ∨ q = T.nb c (σ.dart (σ.num q)) := by
  rcases σ.dart_num q with h | h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h, T.nb_nb])

/-- A sum over darts is a sum over edges of the two darts of each. -/
theorem sum_eq [Fintype E] {M : Type*} [AddCommMonoid M] (g : T.Q → M) :
    ∑ q, g q = ∑ e, (g (σ.dart e) + g (T.nb c (σ.dart e))) := by
  classical
  rw [← Finset.sum_fiberwise Finset.univ σ.num g]
  refine Finset.sum_congr rfl fun e _ => ?_
  have : (Finset.univ.filter fun q => σ.num q = e) = {σ.dart e, T.nb c (σ.dart e)} := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun h => h ▸ σ.eq_dart_or q, ?_⟩
    rintro (rfl | rfl)
    · exact σ.num_dart e
    · rw [σ.num_nb, σ.num_dart]
  rw [this, Finset.sum_pair (T.nb_ne c _).symm]

/-- The restriction of a chain of triangles to the color `c`, as a chain of
edges. -/
def chain : (T.Q → ZMod 2) →ₗ[ZMod 2] (E → ZMod 2) where
  toFun x e := x (σ.dart e) + x (T.nb c (σ.dart e))
  map_add' x y := by
    ext e
    simp only [Pi.add_apply]
    ring
  map_smul' r x := by
    ext e
    simp [mul_add]

@[simp] theorem chain_apply (x : T.Q → ZMod 2) (e : E) :
    σ.chain x e = x (σ.dart e) + x (T.nb c (σ.dart e)) := rfl

/-- The restriction as a function on darts is the chain of edges read at the
edge of each dart. -/
theorem res_eq_chain_num (x : T.Q → ZMod 2) (q : T.Q) :
    T.res c x q = σ.chain x (σ.num q) := by
  rw [chain_apply, ColorTriangulation.res_apply]
  rcases σ.dart_num q with h | h
  · rw [h]
  · rw [h, T.nb_nb, add_comm]

theorem chain_eq_zero_iff (x : T.Q → ZMod 2) : σ.chain x = 0 ↔ x ∈ T.sym c := by
  refine ⟨fun h => LinearMap.mem_ker.2 (funext fun q => ?_), fun h => funext fun e => ?_⟩
  · rw [res_eq_chain_num, h]
    rfl
  · exact congrFun (LinearMap.mem_ker.1 h) (σ.dart e)

/-- A chain of triangles with a prescribed restriction: the chosen dart of
each of its edges. -/
def lift (γ : E → ZMod 2) : T.Q → ZMod 2 :=
  fun q => if σ.dart (σ.num q) = q then γ (σ.num q) else 0

theorem chain_lift (γ : E → ZMod 2) : σ.chain (σ.lift γ) = γ := by
  funext e
  rw [chain_apply, lift, lift, σ.num_nb, σ.num_dart, ite_eq_left rfl,
    ite_eq_right (T.nb_ne c _).symm, add_zero]

/-- `resWeight` counts the edges of the restriction. -/
theorem resWeight_eq_card [Fintype E] (x : T.Q → ZMod 2) :
    T.resWeight c x = (Finset.univ.filter fun e => σ.chain x e ≠ 0).card := by
  have h2 := T.card_support_res c x
  rw [Finset.card_filter, σ.sum_eq] at h2
  have hterm : ∀ e, ((if T.res c x (σ.dart e) ≠ 0 then 1 else 0) +
      (if T.res c x (T.nb c (σ.dart e)) ≠ 0 then 1 else 0) : ℕ) =
      2 * if σ.chain x e ≠ 0 then 1 else 0 := fun e => by
    rw [res_eq_chain_num, res_eq_chain_num, σ.num_nb, σ.num_dart]
    ring
  simp_rw [hterm] at h2
  rw [← Finset.mul_sum, ← Finset.card_filter] at h2
  omega

end EdgeSection

namespace ColorTriangulation

variable (T : ColorTriangulation) {c : Fin 3} {E : Type}

/-- The restricted lattice `R_c` as a graph with faces: the edge `e` joins the
vertices of colors `a` and `b` of its darts and has their vertices of color
`c` on its two sides. -/
def restricted (a b : Fin 3) (σ : EdgeSection T c E) : SurfaceGraph T.V E T.V where
  left e := T.vtx a (σ.dart e)
  right e := T.vtx b (σ.dart e)
  faceL e := T.vtx c (σ.dart e)
  faceR e := T.vtx c (T.nb c (σ.dart e))

variable {T} {a b : Fin 3} (σ : EdgeSection T c E)

/-- The restricted lattice is bipartite. -/
theorem restricted_left_ne_right (hab : a ≠ b) (e e' : E) :
    (T.restricted a b σ).left e ≠ (T.restricted a b σ).right e' := fun h =>
  hab ((T.col_vtx a _).symm.trans ((congrArg T.col h).trans (T.col_vtx b _)))

/-- The boundary of the face of a vertex of color `c` is the restriction of
its check. -/
theorem chain_pull (t : T.V → ZMod 2) :
    σ.chain (T.pull c t) = (T.restricted a b σ).faceBd t := rfl

variable [Fintype E]

/-- The degree parities of the restriction are the syndromes at the vertices
of the other two colors. -/
theorem bd_chain (hac : a ≠ c) (hbc : b ≠ c) (x : T.Q → ZMod 2) :
    (T.restricted a b σ).bd (σ.chain x) = T.push a x + T.push b x := by
  funext f
  rw [Multigraph.bd_apply, Pi.add_apply, push_apply, push_apply, ← Finset.sum_add_distrib,
    σ.sum_eq]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [T.vtx_nb a c hac, T.vtx_nb b c hbc]
  change (x (σ.dart e) + x (T.nb c (σ.dart e))) *
    ((if T.vtx a (σ.dart e) = f then 1 else 0) + if T.vtx b (σ.dart e) = f then 1 else 0) = _
  split_ifs <;> ring

/-- The restriction is an even chain iff the chain of triangles is a
restricted cycle. -/
theorem bd_chain_eq_zero_iff (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b) (x : T.Q → ZMod 2) :
    (T.restricted a b σ).bd (σ.chain x) = 0 ↔ x ∈ T.resCycles c := by
  rw [bd_chain σ hac hbc]
  refine ⟨fun h a' ha' => ?_, fun h => by rw [h a hac, h b hbc, add_zero]⟩
  have hf := fun f => congrFun h f
  simp only [Pi.add_apply, Pi.zero_apply] at hf
  obtain rfl | rfl := eq_or_eq_of_ne hac hbc hab ha'
  · funext f
    by_cases hc : T.col f = a'
    · have := hf f
      rwa [T.push_apply_of_col_ne (c := b) (fun h' => hab (hc.symm.trans h')), add_zero] at this
    · exact T.push_apply_of_col_ne hc x
  · funext f
    by_cases hc : T.col f = a'
    · have := hf f
      rwa [T.push_apply_of_col_ne (c := a) (fun h' => hab (h'.symm.trans hc)), zero_add] at this
    · exact T.push_apply_of_col_ne hc x

/-- Boundaries of faces are even chains. -/
theorem bd_faceBd (hac : a ≠ c) (hbc : b ≠ c) (t : T.V → ZMod 2) :
    (T.restricted a b σ).bd ((T.restricted a b σ).faceBd t) = 0 := by
  rw [← chain_pull, bd_chain σ hac hbc, LinearMap.mem_ker.1 (T.chk_le_ker_push a c ⟨t, rfl⟩),
    LinearMap.mem_ker.1 (T.chk_le_ker_push b c ⟨t, rfl⟩), add_zero]

omit [Fintype E] in
/-- The restriction is a boundary of faces iff the chain of triangles is a
restricted boundary. -/
theorem mem_resBoundaries_iff (x : T.Q → ZMod 2) :
    x ∈ T.resBoundaries c ↔ ∃ t, σ.chain x = (T.restricted a b σ).faceBd t := by
  refine ⟨fun h => ?_, fun ⟨t, ht⟩ => ?_⟩
  · obtain ⟨k, ⟨t, rfl⟩, s, hs, rfl⟩ := Submodule.mem_sup.1 h
    exact ⟨t, by rw [map_add, (σ.chain_eq_zero_iff s).2 hs, add_zero, chain_pull]⟩
  · have hs : x - T.pull c t ∈ T.sym c :=
      (σ.chain_eq_zero_iff _).1 (by rw [map_sub, ht, chain_pull, sub_self])
    have := add_mem (le_sup_left (b := T.sym c) (⟨t, rfl⟩ : T.pull c t ∈ T.chk c))
      (le_sup_right (a := T.chk c) hs)
    rwa [add_sub_cancel] at this

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
