module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.LowerBound

/-!
# The lower bound for one color when the restriction may have two cycles

`lt_chainWeight_of_search` needs `lim < sys + g`: the restriction of a chain
of weight at most `lim` is then a single simple cycle. Here the regime is
`lim < sys + 2 g`. The restriction is a nontrivial simple cycle `W` together
with a *rest* `β` that is zero or one more simple cycle, of at most
`lim - sys` edges (`lt_chainWeight_of_search_rest`).

The bounds for a closed walk `W` are stated for every chain whose restriction
is `W` plus a rest (`WalkBoundRest`), and they survive the rest for two
reasons.

* Odd components (`walkBoundRest_of_walkOK`). A set of vertices of color `c`
  that is closed under the edges of `W` and contains an odd number of them
  carries a dart of the chain that is not on `W`. So the weight is at least
  `|W|` plus the number of such sets, whatever the rest is.
* Nested cuts (`length_add_two_mul_card_le_chainWeight`). Let
  `N 0 ⊆ N 1 ⊆ …` be sets of vertices of color `c`, each containing the
  neighbors of the previous one, and let `J` be the levels at which the set is
  closed under `W` and odd. A level is *spoiled* by the rest if `β` has
  vertices on both sides of it. If the vertices of `β` lie within `ρ` steps of
  one vertex (`Clustered`), at most `2 ρ` consecutive levels are spoiled, and
  every other level of `J` is still crossed by an edge with two darts. With
  `4 ρ ≤ |β|` the edges of `β` pay for the spoiled levels:
  `|W| + 2 |J| ≤ |x|`.

That a short cycle is clustered is itself checked by a search: a second
search (`SearchData.short`) lists all the closed walks of at most `lim - sys`
edges through a base edge, and each of them must have an even number of edges
and lie within a quarter of its length of one vertex (`ShortOK`). The property
is carried back along the automorphism that moved the cycle to the base
(`ball_comp_aut`).

The proof of `lt_chainWeight_of_search_rest` chooses, inside the restriction
of the chain, a nontrivial cycle with the fewest edges (`NontrivialIn`). It is
indecomposable, an automorphism moves a dart of least type of it into the
base, and the first search sees it. The rest is an even chain with fewer than
`2 g` edges, so it is zero or indecomposable, and in the second case the
second search has seen a translate of it.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

/-- A walk through edges of signature zero has signature zero. -/
theorem walkSig_eq_zero {V E : Type} (sig : E → ℕ) :
    ∀ p : List (E × V), (∀ st ∈ p, sig st.1 = 0) → walkSig sig p = 0
  | [], _ => rfl
  | st :: p, h => by
    rw [walkSig, h st List.mem_cons_self,
      walkSig_eq_zero sig p fun st' hst' => h st' (List.mem_cons_of_mem _ hst'), Nat.xor_self]

namespace SearchData

/-- The search for all the closed walks through the edge `e0`, with the steps
of `D`: the signature is `1` on `e0` and `0` elsewhere, so that no closed walk
is discarded, and the potentials are zero. -/
def short (D : SearchData) (e0 : ℕ) (ok : List ℕ → Bool) : SearchData where
  adj := D.adj
  sig := fun e => if e = e0 then 1 else 0
  s := D.s
  d0 := fun _ => 0
  d1 := fun _ => 0
  pre := fun _ => 0
  step := fun aux _ => aux
  ok := fun acc _ => ok acc

end SearchData

/-- The short search of a search that describes a graph describes it too. -/
theorem Encodes.short {V E : Type} {G : Multigraph V E} {D : SearchData} {encV : V → ℕ}
    {encE : E → ℕ} {s : V} {ok : E → Prop} (h : Encodes G D encV encE s ok) (e0 : ℕ)
    (ok' : List ℕ → Bool) : Encodes G (D.short e0 ok') encV encE s ok where
  encV_injective := h.encV_injective
  s_eq := h.s_eq
  adj_complete := h.adj_complete
  pre_s := rfl
  d0_s := rfl
  d0_step := fun _ _ _ _ _ => Nat.zero_le _
  d1_step := fun _ _ _ _ _ => Nat.zero_le _

/-- In a bipartite multigraph an even chain has an even number of edges. -/
theorem Multigraph.even_card_support {V E : Type} [DecidableEq V] [Fintype E]
    (G : Multigraph V E) (hne : ∀ e e', G.left e ≠ G.right e') {α : E → ZMod 2}
    (hα : G.bd α = 0) : Even (Finset.univ.filter fun e => α e ≠ 0).card := by
  classical
  have hsum : ∑ e, α e = 0 := by
    have h1 : ∑ v ∈ Finset.univ.image G.left, G.bd α v = 0 :=
      Finset.sum_eq_zero fun v _ => by rw [hα]; rfl
    simp_rw [Multigraph.bd_apply] at h1
    rw [Finset.sum_comm] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun e _ => ?_
    have hL : ∑ v ∈ Finset.univ.image G.left, (if G.left e = v then (1 : ZMod 2) else 0) = 1 := by
      rw [Finset.sum_ite_eq]
      exact ite_eq_left (Finset.mem_image_of_mem _ (Finset.mem_univ e))
    have hR : ∑ v ∈ Finset.univ.image G.left, (if G.right e = v then (1 : ZMod 2) else 0) = 0 :=
      Finset.sum_eq_zero fun v hv => by
        obtain ⟨e', -, rfl⟩ := Finset.mem_image.1 hv
        exact ite_eq_right fun h => hne e' e h.symm
    rw [← Finset.mul_sum, Finset.sum_add_distrib, hL, hR, add_zero, mul_one]
  have hcard : ((Finset.univ.filter fun e => α e ≠ 0).card : ZMod 2) = ∑ e, α e := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    generalize α e = u
    revert u
    decide
  rw [← ZMod.natCast_eq_zero_iff_even, hcard, hsum]

/-- The edges of a chain are those of a subchain and those of the sum. -/
theorem card_support_add_of_sub {E : Type} [Fintype E] {γ α : E → ZMod 2}
    (hsub : ∀ e, α e ≠ 0 → γ e ≠ 0) :
    (Finset.univ.filter fun e => α e ≠ 0).card +
        (Finset.univ.filter fun e => (γ + α) e ≠ 0).card =
      (Finset.univ.filter fun e => γ e ≠ 0).card := by
  classical
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext e
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, Pi.add_apply]
    have := hsub e
    generalize γ e = g at this ⊢
    generalize α e = a' at this ⊢
    revert g a'
    decide
  · rw [Finset.disjoint_filter]
    intro e _ h1 h2
    have := hsub e h1
    simp only [Pi.add_apply] at h2
    generalize γ e = g at this h2
    generalize α e = a' at h1 h2
    revert g a'
    decide

/-- The chain of a walk without repeated edges has as many edges as the walk
has steps. -/
theorem Multigraph.card_support_chainOf {V E : Type} [Fintype E] [DecidableEq E]
    {W : List (E × V)} (hnd : (W.map Prod.fst).Nodup) :
    (Finset.univ.filter fun e => Multigraph.chainOf W e ≠ 0).card = W.length := by
  rw [← List.length_map (f := Prod.fst), ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext e
  simp [Multigraph.chainOf_apply_of_nodup hnd]

namespace ColorTriangulation

variable {T : ColorTriangulation} {c : Fin 3} {E : Type}

/-! ## Balls of the shrunk lattice -/

/-- `T.Ball c n u v`: the vertex `v` is at most `n` steps from `u` in the
shrunk lattice of the color `c`, where a step goes from the vertex of color
`c` of a triangle to that of the triangle across its `c`-edge. -/
def Ball (T : ColorTriangulation) (c : Fin 3) : ℕ → T.V → T.V → Prop
  | 0, u, v => v = u
  | n + 1, u, v => T.Ball c n u v ∨ ∃ q, T.Ball c n u (T.vtx c q) ∧ v = T.vtx c (T.nb c q)

theorem ball_succ {n : ℕ} {u v : T.V} : T.Ball c (n + 1) u v ↔
    T.Ball c n u v ∨ ∃ q, T.Ball c n u (T.vtx c q) ∧ v = T.vtx c (T.nb c q) := Iff.rfl

/-- Automorphisms preserve balls. -/
theorem ball_comp_aut {φ : Equiv.Perm T.Q} (hφ : T.IsAut φ) {q0 : T.Q} :
    ∀ (n : ℕ) (q : T.Q), T.Ball c n (T.vtx c q0) (T.vtx c q) →
      T.Ball c n (T.vtx c (φ q0)) (T.vtx c (φ q))
  | 0, _, h => hφ.vtx_eq h
  | n + 1, q, h => by
    rcases ball_succ.1 h with h | ⟨q1, h1, h2⟩
    · exact Or.inl (ball_comp_aut hφ n q h)
    · refine Or.inr ⟨φ q1, ball_comp_aut hφ n q1 h1, ?_⟩
      rw [← hφ c q1]
      exact hφ.vtx_eq h2

/-- In a family of sets each containing the neighbors of the previous one, the
ball of radius `n` around a vertex of the set `j` lies in the set `j + n`. -/
theorem ball_up {N : ℕ → T.V → Bool} (hmono : ∀ j f, N j f = true → N (j + 1) f = true)
    (hnbr : ∀ j q, N j (T.vtx c q) = true → N (j + 1) (T.vtx c (T.nb c q)) = true) {u : T.V}
    {j : ℕ} (hu : N j u = true) : ∀ (n : ℕ) (v : T.V), T.Ball c n u v → N (j + n) v = true
  | 0, v, h => by
    rw [show v = u from h]
    exact hu
  | n + 1, v, h => by
    rcases ball_succ.1 h with h | ⟨q, h1, rfl⟩
    · exact hmono _ _ (ball_up hmono hnbr hu n v h)
    · exact hnbr _ _ (ball_up hmono hnbr hu n _ h1)

/-- In such a family, if a vertex of the ball of radius `n` around `u` lies in
the set `j`, then `u` lies in the set `j + n`. -/
theorem ball_down {N : ℕ → T.V → Bool} (hmono : ∀ j f, N j f = true → N (j + 1) f = true)
    (hnbr : ∀ j q, N j (T.vtx c q) = true → N (j + 1) (T.vtx c (T.nb c q)) = true) {u : T.V} :
    ∀ (n j : ℕ) (v : T.V), T.Ball c n u v → N j v = true → N (j + n) u = true
  | 0, _, v, h, hv => by
    rw [← show v = u from h]
    exact hv
  | n + 1, j, v, h, hv => by
    rcases ball_succ.1 h with h | ⟨q, h1, rfl⟩
    · exact hmono _ _ (ball_down hmono hnbr n j v h hv)
    · have h2 := hnbr j (T.nb c q) hv
      rw [T.nb_nb] at h2
      have := ball_down hmono hnbr n (j + 1) _ h1 h2
      rwa [Nat.add_right_comm] at this

/-! ## Bounds for a walk inside the restriction -/

/-- A chain whose restriction contains the walk `W` has exactly one dart on
each edge of `W`. -/
theorem card_darts_on_walk [Finite E] [DecidableEq E] (σ : EdgeSection T c E)
    {x : T.Q → ZMod 2} {W : List (E × T.V)} (hnd : (W.map Prod.fst).Nodup)
    (hW : ∀ e ∈ W.map Prod.fst, σ.chain x e ≠ 0) :
    (Finset.univ.filter fun q => x q ≠ 0 ∧ σ.num q ∈ W.map Prod.fst).card = W.length := by
  classical
  cases nonempty_fintype E
  rw [Finset.card_filter, σ.sum_eq]
  have hterm : ∀ e, ((if x (σ.dart e) ≠ 0 ∧ σ.num (σ.dart e) ∈ W.map Prod.fst then 1 else 0) +
      (if x (T.nb c (σ.dart e)) ≠ 0 ∧ σ.num (T.nb c (σ.dart e)) ∈ W.map Prod.fst then 1
        else 0) : ℕ) = if e ∈ W.map Prod.fst then 1 else 0 := by
    intro e
    rw [σ.num_nb, σ.num_dart]
    by_cases he : e ∈ W.map Prod.fst
    · have hc := hW e he
      rw [EdgeSection.chain_apply] at hc
      simp only [he, and_true, ite_true]
      generalize x (σ.dart e) = u at hc ⊢
      generalize x (T.nb c (σ.dart e)) = w at hc ⊢
      revert u w
      decide
    · simp only [he, and_false, ite_false]
  simp_rw [hterm]
  rw [← Finset.card_filter, ← List.length_map (f := Prod.fst),
    ← List.toFinset_card_of_nodup hnd]
  congr 1
  ext e
  simp

/-- **Odd components cost a dart each, whatever else the restriction
contains.** Let `x` have an even number of darts at every vertex of color `c`,
and let its restriction contain the closed walk `W`. If the vertices of color
`c` are labelled so that the two ends of every edge of `W` have the same
label, every label carried by an odd number of edges of `W` is the label of a
dart of `x` that is not on `W`. -/
theorem length_add_length_le_chainWeight [Finite E] (σ : EdgeSection T c E)
    {x : T.Q → ZMod 2} (hx : T.push c x = 0) {W : List (E × T.V)}
    (hnd : (W.map Prod.fst).Nodup) (hW : ∀ e ∈ W.map Prod.fst, σ.chain x e ≠ 0)
    (lab : T.V → ℕ) {R : List ℕ} (hR : R.Nodup)
    (hcl : ∀ st ∈ W, lab (T.vtx c (σ.dart st.1)) = lab (T.vtx c (T.nb c (σ.dart st.1))))
    (hodd : ∀ r ∈ R, Odd (W.filter fun st => lab (T.vtx c (σ.dart st.1)) = r).length) :
    W.length + R.length ≤ T.homologicalCode.chainWeight x := by
  classical
  cases nonempty_fintype E
  have hone : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
  have key : ∀ r ∈ R, ∃ q, lab (T.vtx c q) = r ∧ x q ≠ 0 ∧ σ.num q ∉ W.map Prod.fst := by
    intro r hr
    by_contra hno
    push Not at hno
    -- the darts of `x` at the vertices labelled `r` are even in number
    have hzero : ∑ q, (if lab (T.vtx c q) = r then x q else 0) = 0 := by
      have hq : ∀ q, (if lab (T.vtx c q) = r then x q else 0) =
          ∑ f, if lab f = r then (if T.vtx c q = f then x q else 0) else 0 := fun q => by
        rw [Finset.sum_eq_single (T.vtx c q) (fun f _ hf => by
          rw [ite_eq_right (Ne.symm hf)]
          exact ite_self _) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      simp_rw [hq]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      by_cases hf : lab f = r
      · simp only [hf, ite_true]
        exact congrFun hx f
      · simp only [hf, ite_false, Finset.sum_const_zero]
    -- edge by edge, they are the edges of `W` with label `r`
    have hedge : ∀ e, (if lab (T.vtx c (σ.dart e)) = r then x (σ.dart e) else 0) +
        (if lab (T.vtx c (T.nb c (σ.dart e))) = r then x (T.nb c (σ.dart e)) else 0) =
        if e ∈ W.map Prod.fst ∧ lab (T.vtx c (σ.dart e)) = r then 1 else 0 := by
      intro e
      by_cases he : e ∈ W.map Prod.fst
      · obtain ⟨st, hst, rfl⟩ := List.mem_map.1 he
        have hc := hone _ (hW _ he)
        rw [EdgeSection.chain_apply] at hc
        rw [← hcl st hst]
        by_cases hl : lab (T.vtx c (σ.dart st.1)) = r
        · simp only [hl, ite_true, he, and_self, hc]
        · simp only [hl, ite_false, and_false, add_zero]
      · have h1 : (if lab (T.vtx c (σ.dart e)) = r then x (σ.dart e) else 0) = 0 := by
          by_cases hl : lab (T.vtx c (σ.dart e)) = r
          · rw [ite_eq_left hl]
            by_contra hxd
            exact he (by simpa only [σ.num_dart] using hno _ hl hxd)
          · exact ite_eq_right hl
        have h2 : (if lab (T.vtx c (T.nb c (σ.dart e))) = r then x (T.nb c (σ.dart e))
            else 0) = 0 := by
          by_cases hl : lab (T.vtx c (T.nb c (σ.dart e))) = r
          · rw [ite_eq_left hl]
            by_contra hxd
            exact he (by simpa only [σ.num_nb, σ.num_dart] using hno _ hl hxd)
          · exact ite_eq_right hl
        rw [h1, h2, add_zero, ite_eq_right fun h => he h.1]
    have hcount : (Finset.univ.filter fun e => e ∈ W.map Prod.fst ∧
        lab (T.vtx c (σ.dart e)) = r).card =
        (W.filter fun st => lab (T.vtx c (σ.dart st.1)) = r).length := by
      have hfm : (W.map Prod.fst).filter (fun e => lab (T.vtx c (σ.dart e)) = r) =
          (W.filter fun st => lab (T.vtx c (σ.dart st.1)) = r).map Prod.fst := by
        rw [List.filter_map]
        rfl
      rw [← List.length_map (f := Prod.fst), ← hfm,
        ← List.toFinset_card_of_nodup (hnd.filter _)]
      congr 1
      ext e
      simp
    rw [σ.sum_eq] at hzero
    simp_rw [hedge] at hzero
    rw [Finset.sum_boole, hcount, (ZMod.natCast_eq_one_iff_odd).2 (hodd r hr)] at hzero
    exact one_ne_zero hzero
  have hA := card_darts_on_walk σ hnd hW
  have hsplit : T.homologicalCode.chainWeight x =
      (Finset.univ.filter fun q => x q ≠ 0 ∧ σ.num q ∈ W.map Prod.fst).card +
        (Finset.univ.filter fun q => x q ≠ 0 ∧ σ.num q ∉ W.map Prod.fst).card := by
    unfold HomologicalCode.chainWeight HomologicalCode.chainSupport
    rw [← Finset.filter_filter, ← Finset.filter_filter]
    exact (Finset.card_filter_add_card_filter_not _).symm
  have hB : R.length ≤
      (Finset.univ.filter fun q => x q ≠ 0 ∧ σ.num q ∉ W.map Prod.fst).card := by
    rcases R with _ | ⟨r0, R'⟩
    · exact Nat.zero_le _
    · obtain ⟨q0, -⟩ := key r0 (by simp)
      have : Nonempty T.Q := ⟨q0⟩
      choose! f hf using key
      rw [← List.toFinset_card_of_nodup hR]
      refine Finset.card_le_card_of_injOn f (fun r hr => ?_) (fun r hr r' hr' h => ?_)
      · have := hf r (List.mem_toFinset.1 (Finset.mem_coe.1 hr))
        exact Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_univ _, this.2⟩)
      · rw [← (hf r (List.mem_toFinset.1 (Finset.mem_coe.1 hr))).1,
          ← (hf r' (List.mem_toFinset.1 (Finset.mem_coe.1 hr'))).1, h]
  omega

/-- A set of vertices of color `c` that is closed under the edges of the
restriction of `x` and contains an odd number of them is left by an edge
carrying two darts. -/
theorem exists_crossing_full_dart_of_chain [Fintype E] (σ : EdgeSection T c E)
    {x : T.Q → ZMod 2} (hx : T.push c x = 0) (P : T.V → Bool)
    (hcl : ∀ e, σ.chain x e ≠ 0 → P (T.vtx c (σ.dart e)) = P (T.vtx c (T.nb c (σ.dart e))))
    (hodd : ∑ e, (if σ.chain x e ≠ 0 ∧ P (T.vtx c (σ.dart e)) = true then (1 : ZMod 2)
      else 0) = 1) :
    ∃ q, P (T.vtx c q) = true ∧ P (T.vtx c (T.nb c q)) = false ∧ x q ≠ 0 ∧
      x (T.nb c q) ≠ 0 := by
  classical
  have h1 : ∑ q, (if P (T.vtx c q) = true then x q * x (T.nb c q) else 0) = 1 := by
    have hzero : ∑ q, (if P (T.vtx c q) = true then x q else 0) = 0 := by
      have hq : ∀ q, (if P (T.vtx c q) = true then x q else 0) =
          ∑ f, if P f = true then (if T.vtx c q = f then x q else 0) else 0 := fun q => by
        rw [Finset.sum_eq_single (T.vtx c q) (fun f _ hf => by
          rw [ite_eq_right (Ne.symm hf)]
          exact ite_self _) (fun h => absurd (Finset.mem_univ _) h), ite_eq_left rfl]
      simp_rw [hq]
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun f _ => ?_
      by_cases hf : P f = true
      · simp only [hf, ite_true]
        exact congrFun hx f
      · exact Finset.sum_eq_zero fun q _ => ite_eq_right hf
    have hone : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
    have hval : ∀ u w : ZMod 2, u * (1 + w) + w * (1 + u) = u + w := by decide
    have hval0 : ∀ u : ZMod 2, u * (1 + u) = 0 := by decide
    have hedge : ∀ e,
        (if P (T.vtx c (σ.dart e)) = true then
          x (σ.dart e) * (1 + x (T.nb c (σ.dart e))) else 0) +
        (if P (T.vtx c (T.nb c (σ.dart e))) = true then
          x (T.nb c (σ.dart e)) * (1 + x (T.nb c (T.nb c (σ.dart e)))) else 0) =
        if σ.chain x e ≠ 0 ∧ P (T.vtx c (σ.dart e)) = true then 1 else 0 := by
      intro e
      rw [T.nb_nb]
      by_cases he : σ.chain x e ≠ 0
      · have hc := hone _ he
        rw [EdgeSection.chain_apply] at hc
        rw [← hcl e he]
        by_cases hl : P (T.vtx c (σ.dart e)) = true
        · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left ⟨he, hl⟩, hval, hc]
        · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right fun h => hl h.2, add_zero]
      · have heq : x (σ.dart e) = x (T.nb c (σ.dart e)) := by
          rw [not_not, EdgeSection.chain_apply] at he
          exact CharTwo.add_eq_zero.1 he
        rw [ite_eq_right (c := σ.chain x e ≠ 0 ∧ _) fun h => he h.1, ← heq, hval0]
        simp
    have hsplit : ∀ q, (if P (T.vtx c q) = true then x q else 0) =
        (if P (T.vtx c q) = true then x q * (1 + x (T.nb c q)) else 0) +
          (if P (T.vtx c q) = true then x q * x (T.nb c q) else 0) := fun q => by
      have h3 : ∀ u w : ZMod 2, u = u * (1 + w) + u * w := by decide
      split_ifs
      · exact h3 _ _
      · simp
    simp_rw [hsplit] at hzero
    rw [Finset.sum_add_distrib, σ.sum_eq
      (fun q => if P (T.vtx c q) = true then x q * (1 + x (T.nb c q)) else 0)] at hzero
    simp_rw [hedge] at hzero
    rw [hodd] at hzero
    exact (CharTwo.add_eq_zero.1 hzero).symm
  by_contra hno
  push Not at hno
  have hinv : ∑ q, (if P (T.vtx c q) = true ∧ P (T.vtx c (T.nb c q)) = true then
      x q * x (T.nb c q) else 0) = 0 :=
    T.sum_eq_zero_of_nb_invariant c _ fun q => by
      rw [T.nb_nb]
      exact if_congr and_comm (mul_comm _ _) rfl
  have h0 : ∑ q, (if P (T.vtx c q) = true then x q * x (T.nb c q) else 0) = 0 := by
    refine Eq.trans (Finset.sum_congr rfl fun q _ => ?_) hinv
    by_cases hp : P (T.vtx c q) = true
    · by_cases hp' : P (T.vtx c (T.nb c q)) = true
      · rw [ite_eq_left hp, ite_eq_left ⟨hp, hp'⟩]
      · have hp'' : P (T.vtx c (T.nb c q)) = false := by simpa using hp'
        rw [ite_eq_left hp, ite_eq_right fun h => hp' h.2]
        by_cases hxq : x q = 0
        · rw [hxq, zero_mul]
        · rw [hno q hp hp'' hxq, mul_zero]
    · rw [ite_eq_right hp, ite_eq_right fun h => hp h.1]
  rw [h0] at h1
  exact zero_ne_one h1

/-- **Crossed levels cost a pair of darts each.** In a family of sets of
vertices of color `c`, each containing the previous one and its neighbors (in
the shrunk lattice), the levels that are left by an edge with two darts give
distinct such edges. -/
theorem two_mul_card_le_fullWeight {x : T.Q → ZMod 2} (N : ℕ → T.V → Bool) (J : Finset ℕ)
    (hmono : ∀ j f, N j f = true → N (j + 1) f = true)
    (hnbr : ∀ j q, N j (T.vtx c q) = true → N (j + 1) (T.vtx c (T.nb c q)) = true)
    (hcross : ∀ j ∈ J, ∃ q, N j (T.vtx c q) = true ∧ N j (T.vtx c (T.nb c q)) = false ∧
      x q ≠ 0 ∧ x (T.nb c q) ≠ 0) :
    2 * J.card ≤ T.fullWeight c x := by
  classical
  have hmono' : ∀ i j, i ≤ j → ∀ f, N i f = true → N j f = true := by
    intro i j hij
    induction hij with
    | refl => exact fun f h => h
    | step _ ih => exact fun f h => hmono _ f (ih f h)
  rcases J.eq_empty_or_nonempty with rfl | ⟨j0, hj0⟩
  · simp
  obtain ⟨q0, -⟩ := hcross j0 hj0
  have : Nonempty T.Q := ⟨q0⟩
  choose! qf hqf using hcross
  let φ : J × Bool → T.Q := fun p => if p.2 then T.nb c (qf p.1) else qf p.1
  have hφf : ∀ j : J, φ (j, false) = qf j := fun _ => rfl
  have hφt : ∀ j : J, φ (j, true) = T.nb c (qf j) := fun _ => rfl
  have hmem : ∀ p, φ p ∈ Finset.univ.filter fun q => x q ≠ 0 ∧ x (T.nb c q) ≠ 0 := by
    rintro ⟨j, b⟩
    obtain ⟨-, -, h3, h4⟩ := hqf j j.2
    cases b
    · rw [hφf]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4⟩
    · rw [hφt]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h4, by rw [T.nb_nb]; exact h3⟩
  have hin : ∀ (i j : J) (b : Bool), i.val < j.val →
      N j (T.vtx c (φ (i, b))) = true ∧ N j (T.vtx c (T.nb c (φ (i, b)))) = true := by
    intro i j b hij
    obtain ⟨h1, -, -, -⟩ := hqf i i.2
    have ha : N j (T.vtx c (qf i)) = true := hmono' i j hij.le _ h1
    have hb : N j (T.vtx c (T.nb c (qf i))) = true := hmono' (i + 1) j hij _ (hnbr i _ h1)
    cases b
    · rw [hφf]
      exact ⟨ha, hb⟩
    · rw [hφt, T.nb_nb]
      exact ⟨hb, ha⟩
  have hout : ∀ (j : J) (b : Bool),
      ¬ (N j (T.vtx c (φ (j, b))) = true ∧ N j (T.vtx c (T.nb c (φ (j, b)))) = true) := by
    intro j b h
    obtain ⟨-, h2, -, -⟩ := hqf j j.2
    cases b
    · rw [hφf] at h
      rw [h2] at h
      exact absurd h.2 (by decide)
    · rw [hφt] at h
      rw [h2] at h
      exact absurd h.1 (by decide)
  have hinj : Function.Injective φ := by
    rintro ⟨i, b⟩ ⟨j, b'⟩ h
    rcases lt_trichotomy i.val j.val with hij | hij | hij
    · exact absurd (h ▸ hin i j b hij) (hout j b')
    · have hij' : i = j := Subtype.ext hij
      subst hij'
      cases b <;> cases b'
      · rfl
      · rw [hφf, hφt] at h
        exact absurd h.symm (T.nb_ne c _)
      · rw [hφf, hφt] at h
        exact absurd h (T.nb_ne c _)
      · rfl
    · exact absurd (h.symm ▸ hin j i b' hij) (hout i b)
  have hcard := Finset.card_le_card_of_injOn (s := Finset.univ) φ (fun p _ => hmem p) hinj.injOn
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_coe, Fintype.card_bool] at hcard
  unfold fullWeight
  omega

/-- The vertices of color `c` at the edges of `β` lie within `ρ` steps of one
vertex of color `c`. -/
def Clustered (σ : EdgeSection T c E) (ρ : ℕ) (β : E → ZMod 2) : Prop :=
  ∃ q0 : T.Q, ∀ e, β e ≠ 0 → T.Ball c ρ (T.vtx c q0) (T.vtx c (σ.dart e)) ∧
    T.Ball c ρ (T.vtx c q0) (T.vtx c (T.nb c (σ.dart e)))

/-- What the lower bound needs to know about the rest of a restriction: an
even number of edges, within a quarter of that number of one vertex. -/
def RestOK [Fintype E] (σ : EdgeSection T c E) (β : E → ZMod 2) : Prop :=
  Even (Finset.univ.filter fun e => β e ≠ 0).card ∧
    Clustered σ ((Finset.univ.filter fun e => β e ≠ 0).card / 4) β

/-- What the second search must establish for a closed walk: an even number
of edges, within a quarter of that number of one vertex. -/
def ShortOK [DecidableEq E] (σ : EdgeSection T c E) (W : List (E × T.V)) : Prop :=
  Even W.length ∧ Clustered σ (W.length / 4) (Multigraph.chainOf W)

/-- **Nested cuts with a rest.** Let the restriction of `x` be the closed walk
`W` and a rest `β`, zero or clustered. Let `N 0 ⊆ N 1 ⊆ …` be sets of vertices
of color `c`, each containing the neighbors of the previous one and eventually
everything, and `J` a set of levels at which the set is closed under the edges
of `W` and contains an odd number of them. Then `|W| + 2 |J| ≤ |x|`: all
levels of `J` but at most `2 ρ` are crossed by an edge with two darts, and the
rest has at least `4 ρ` edges. -/
theorem length_add_two_mul_card_le_chainWeight [Fintype E] [DecidableEq E]
    (σ : EdgeSection T c E) {x : T.Q → ZMod 2} (hx : T.push c x = 0) {W : List (E × T.V)}
    (hnd : (W.map Prod.fst).Nodup) {β : E → ZMod 2}
    (hch : σ.chain x = Multigraph.chainOf W + β)
    (hdis : ∀ e, Multigraph.chainOf W e ≠ 0 → β e = 0) (hβ : β ≠ 0 → RestOK σ β)
    (N : ℕ → T.V → Bool) (J : Finset ℕ)
    (hcl : ∀ j ∈ J, ∀ st ∈ W,
      N j (T.vtx c (σ.dart st.1)) = N j (T.vtx c (T.nb c (σ.dart st.1))))
    (hodd : ∀ j ∈ J, Odd (W.filter fun st => N j (T.vtx c (σ.dart st.1))).length)
    (hmono : ∀ j f, N j f = true → N (j + 1) f = true)
    (hnbr : ∀ j q, N j (T.vtx c q) = true → N (j + 1) (T.vtx c (T.nb c q)) = true)
    (hfull : ∃ r, ∀ f, N r f = true) :
    W.length + 2 * J.card ≤ T.homologicalCode.chainWeight x := by
  classical
  have hmono' : ∀ i j, i ≤ j → ∀ f, N i f = true → N j f = true := by
    intro i j hij
    induction hij with
    | refl => exact fun f h => h
    | step _ ih => exact fun f h => hmono _ f (ih f h)
  have hmemW : ∀ e, e ∈ W.map Prod.fst → Multigraph.chainOf W e ≠ 0 := fun e he => by
    rw [Multigraph.chainOf_apply_of_nodup hnd, ite_eq_left he]
    exact one_ne_zero
  -- the weight of `x`
  have hres : T.resWeight c x = W.length + (Finset.univ.filter fun e => β e ≠ 0).card := by
    have hsub : ∀ e, β e ≠ 0 → σ.chain x e ≠ 0 := by
      intro e he
      rw [hch, Pi.add_apply]
      have := hdis e
      generalize Multigraph.chainOf W e = w at this ⊢
      generalize β e = b' at he this ⊢
      revert w b'
      decide
    have h1 := card_support_add_of_sub hsub
    have h2 : σ.chain x + β = Multigraph.chainOf W := by
      funext e
      rw [hch, Pi.add_apply, Pi.add_apply]
      have h3 : ∀ w b' : ZMod 2, w + b' + b' = w := by decide
      exact h3 _ _
    rw [h2, Multigraph.card_support_chainOf hnd] at h1
    rw [σ.resWeight_eq_card, ← h1, add_comm]
  have hw := T.chainWeight_eq_resWeight_add_fullWeight c x
  have heven : Even (Finset.univ.filter fun e => β e ≠ 0).card := by
    by_cases h0 : β = 0
    · rw [h0]
      simp
    · exact (hβ h0).1
  -- a level that the rest does not straddle is crossed
  have cross : ∀ j ∈ J,
      ((∀ e, β e ≠ 0 → N j (T.vtx c (σ.dart e)) = true ∧
          N j (T.vtx c (T.nb c (σ.dart e))) = true) ∨
        (∀ e, β e ≠ 0 → N j (T.vtx c (σ.dart e)) = false ∧
          N j (T.vtx c (T.nb c (σ.dart e))) = false)) →
      ∃ q, N j (T.vtx c q) = true ∧ N j (T.vtx c (T.nb c q)) = false ∧ x q ≠ 0 ∧
        x (T.nb c q) ≠ 0 := by
    intro j hj hβj
    have hβe : ∀ e, e ∉ W.map Prod.fst → σ.chain x e = β e := fun e he => by
      rw [hch, Pi.add_apply, Multigraph.chainOf_apply_of_nodup hnd, ite_eq_right he, zero_add]
    refine exists_crossing_full_dart_of_chain σ hx (N j) (fun e he => ?_) ?_
    · by_cases heW : e ∈ W.map Prod.fst
      · obtain ⟨st, hst, rfl⟩ := List.mem_map.1 heW
        exact hcl j hj st hst
      · rw [hβe e heW] at he
        rcases hβj with h | h
        · rw [(h e he).1, (h e he).2]
        · rw [(h e he).1, (h e he).2]
    · have hpt : ∀ e, (if σ.chain x e ≠ 0 ∧ N j (T.vtx c (σ.dart e)) = true then (1 : ZMod 2)
          else 0) =
          (if e ∈ W.map Prod.fst ∧ N j (T.vtx c (σ.dart e)) = true then 1 else 0) +
            (if β e ≠ 0 ∧ N j (T.vtx c (σ.dart e)) = true then 1 else 0) := by
        intro e
        by_cases heW : e ∈ W.map Prod.fst
        · have h0 : β e = 0 := hdis e (hmemW e heW)
          have hce : σ.chain x e ≠ 0 := by
            rw [hch, Pi.add_apply, h0, add_zero]
            exact hmemW e heW
          rw [ite_eq_right (c := β e ≠ 0 ∧ _) fun h => h.1 h0, add_zero]
          exact if_congr ⟨fun h => ⟨heW, h.2⟩, fun h => ⟨hce, h.2⟩⟩ rfl rfl
        · rw [hβe e heW, ite_eq_right (c := e ∈ W.map Prod.fst ∧ _) fun h => heW h.1, zero_add]
      have hcount : (Finset.univ.filter fun e => e ∈ W.map Prod.fst ∧
          N j (T.vtx c (σ.dart e)) = true).card =
          (W.filter fun st => N j (T.vtx c (σ.dart st.1))).length := by
        have hfm : (W.map Prod.fst).filter (fun e => N j (T.vtx c (σ.dart e))) =
            (W.filter fun st => N j (T.vtx c (σ.dart st.1))).map Prod.fst := by
          rw [List.filter_map]
          rfl
        rw [← List.length_map (f := Prod.fst), ← hfm,
          ← List.toFinset_card_of_nodup (hnd.filter _)]
        congr 1
        ext e
        simp
      simp_rw [hpt]
      rw [Finset.sum_add_distrib, Finset.sum_boole, hcount,
        (ZMod.natCast_eq_one_iff_odd).2 (hodd j hj)]
      have h2 : ∑ e, (if β e ≠ 0 ∧ N j (T.vtx c (σ.dart e)) = true then (1 : ZMod 2) else 0) =
          0 := by
        rcases hβj with h | h
        · have : ∀ e, (if β e ≠ 0 ∧ N j (T.vtx c (σ.dart e)) = true then (1 : ZMod 2)
              else 0) = if β e ≠ 0 then 1 else 0 := fun e =>
            if_congr ⟨fun h' => h'.1, fun h' => ⟨h', (h e h').1⟩⟩ rfl rfl
          simp_rw [this]
          rw [Finset.sum_boole]
          exact (ZMod.natCast_eq_zero_iff_even).2 heven
        · refine Finset.sum_eq_zero fun e _ => ite_eq_right fun h' => ?_
          rw [(h e h'.1).1] at h'
          exact absurd h'.2 (by decide)
      rw [h2, add_zero]
  -- all levels but a window around the rest are crossed
  obtain ⟨J', hJ'card, hJ'cross⟩ : ∃ J' : Finset ℕ,
      J.card ≤ J'.card + 2 * ((Finset.univ.filter fun e => β e ≠ 0).card / 4) ∧
      ∀ j ∈ J', ∃ q, N j (T.vtx c q) = true ∧ N j (T.vtx c (T.nb c q)) = false ∧ x q ≠ 0 ∧
        x (T.nb c q) ≠ 0 := by
    by_cases h0 : β = 0
    · exact ⟨J, Nat.le_add_right _ _, fun j hj => cross j hj
        (Or.inr fun e he => absurd (by rw [h0]; rfl) he)⟩
    · obtain ⟨-, q0, hq0⟩ := hβ h0
      obtain ⟨ρ, hρ⟩ : ∃ ρ, ρ = (Finset.univ.filter fun e => β e ≠ 0).card / 4 := ⟨_, rfl⟩
      rw [← hρ] at hq0 ⊢
      have hex : ∃ i, N i (T.vtx c q0) = true := let ⟨r, hr⟩ := hfull; ⟨r, hr _⟩
      have hi0 : N (Nat.find hex) (T.vtx c q0) = true := Nat.find_spec hex
      refine ⟨J.filter fun j => j + ρ < Nat.find hex ∨ Nat.find hex + ρ ≤ j, ?_,
        fun j hj => ?_⟩
      · have hsub : J \ (J.filter fun j => j + ρ < Nat.find hex ∨ Nat.find hex + ρ ≤ j) ⊆
            Finset.Ico (Nat.find hex - ρ) (Nat.find hex + ρ) := by
          intro j hj
          rw [Finset.mem_sdiff, Finset.mem_filter] at hj
          rw [Finset.mem_Ico]
          have hj' : ¬ (j + ρ < Nat.find hex ∨ Nat.find hex + ρ ≤ j) := fun h => hj.2 ⟨hj.1, h⟩
          omega
        have h1 := Finset.card_le_card hsub
        rw [Nat.card_Ico] at h1
        have h2 := Finset.card_sdiff_add_card_eq_card
          (Finset.filter_subset (fun j => j + ρ < Nat.find hex ∨ Nat.find hex + ρ ≤ j) J)
        omega
      · obtain ⟨hjJ, hj⟩ := Finset.mem_filter.1 hj
        refine cross j hjJ ?_
        rcases hj with hj | hj
        · refine Or.inr fun e he => ⟨?_, ?_⟩
          · by_contra hne
            have ht : N j (T.vtx c (σ.dart e)) = true := by simpa using hne
            have := Nat.find_min' hex (ball_down hmono hnbr ρ j _ (hq0 e he).1 ht)
            omega
          · by_contra hne
            have ht : N j (T.vtx c (T.nb c (σ.dart e))) = true := by simpa using hne
            have := Nat.find_min' hex (ball_down hmono hnbr ρ j _ (hq0 e he).2 ht)
            omega
        · exact Or.inl fun e he =>
            ⟨hmono' _ j hj _ (ball_up hmono hnbr hi0 ρ _ (hq0 e he).1),
              hmono' _ j hj _ (ball_up hmono hnbr hi0 ρ _ (hq0 e he).2)⟩
  have hfw := two_mul_card_le_fullWeight N J' hmono hnbr hJ'cross
  omega

/-- What the first search must establish for a closed walk `W` when the
restriction may contain a rest: `W` has at least `sys` edges, and every chain
with an even number of darts at each vertex of color `c`, whose restriction is
`W` and a rest that is zero or clustered, has weight more than `lim`. -/
def WalkBoundRest [Fintype E] [DecidableEq E] (σ : EdgeSection T c E) (lim sys : ℕ)
    (W : List (E × T.V)) : Prop :=
  sys ≤ W.length ∧ ∀ (x : T.Q → ZMod 2) (β : E → ZMod 2), T.push c x = 0 →
    (W.map Prod.fst).Nodup → σ.chain x = Multigraph.chainOf W + β →
    (∀ e, Multigraph.chainOf W e ≠ 0 → β e = 0) → (β ≠ 0 → RestOK σ β) →
    lim < T.homologicalCode.chainWeight x

/-- The count of odd components gives a `WalkBoundRest`. -/
theorem walkBoundRest_of_walkOK [Fintype E] [DecidableEq E] {a b : Fin 3}
    (σ : EdgeSection T c E) {lim sys : ℕ} {W : List (E × T.V)}
    (h : WalkOK (T.restricted a b σ) lim sys W) : WalkBoundRest σ lim sys W := by
  obtain ⟨h1, lab, R, hR, hlt, hcl, hodd⟩ := h
  refine ⟨h1, fun x β hx hnd hch hdis _ => ?_⟩
  have hW : ∀ e ∈ W.map Prod.fst, σ.chain x e ≠ 0 := by
    intro e he
    have hne : Multigraph.chainOf W e ≠ 0 := by
      rw [Multigraph.chainOf_apply_of_nodup hnd, ite_eq_left he]
      exact one_ne_zero
    rw [hch, Pi.add_apply, hdis e hne, add_zero]
    exact hne
  have := length_add_length_le_chainWeight σ hx hnd hW lab hR hcl hodd
  omega

/-- `u` is a nontrivial restricted cycle inside the restriction of `z`. -/
def NontrivialIn (T : ColorTriangulation) (c : Fin 3) (z u : T.Q → ZMod 2) : Prop :=
  u ∈ T.resCycles c ∧ u ∉ T.resBoundaries c ∧ ∀ q, T.res c u q ≠ 0 → T.res c z q ≠ 0

theorem res_comp_aut {ψ : Equiv.Perm T.Q} (hψ : T.IsAut ψ) (y : T.Q → ZMod 2) (q : T.Q) :
    T.res c (y ∘ ψ) q = T.res c y (ψ q) := by
  simp only [res_apply, Function.comp_apply, hψ c q]

theorem NontrivialIn.comp {ψ : Equiv.Perm T.Q} (hψ : T.IsAut ψ) {z u : T.Q → ZMod 2}
    (h : T.NontrivialIn c z u) : T.NontrivialIn c (z ∘ ψ) (u ∘ ψ) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨hψ.comp_mem_resCycles h1, fun h => h2 (hψ.comp_mem_resBoundaries_iff.1 h),
    fun q hq => ?_⟩
  rw [res_comp_aut hψ] at hq ⊢
  exact h3 _ hq

/-- **The lower bound certified by two searches.** As
`lt_chainWeight_of_search`, in the regime `lim < sys + 2 g`: the first search
establishes `WalkBoundRest` for the nontrivial closed walks through a base
edge of at most `lim` edges, the second `ShortOK` for all the closed walks
through a base edge of at most `lim - sys` edges. Every zero-syndrome chain
whose restriction to `c` is not a boundary has weight more than `lim`. -/
theorem lt_chainWeight_of_search_rest [Fintype E] [DecidableEq E] {a b : Fin 3} (hac : a ≠ c)
    (hbc : b ≠ c) (hab : a ≠ b)
    (σ : EdgeSection T c E) (sig : E → ℕ) (C : TreeCotree (T.restricted a b σ) sig)
    (hsigF : ∀ i t, sigBit sig i ((T.restricted a b σ).faceBd t) = 0)
    (B : T.Q → Prop) (ty : T.Q → ℕ)
    (hB : ∀ q, ∃ φ, T.IsAut φ ∧ B (φ q) ∧ ∀ q', ty (φ q') = ty q')
    (encV : T.V → ℕ) (encE : E → ℕ) {lim sys : ℕ}
    (hsearch : ∀ q0, B q0 → ty q0 ≤ ty (T.nb c q0) → ∃ D : SearchData,
      Encodes (T.restricted a b σ).toMultigraph D encV encE
        ((T.restricted a b σ).left (σ.num q0))
        (fun e => ty q0 ≤ ty (σ.dart e) ∧ ty q0 ≤ ty (T.nb c (σ.dart e))) ∧
      (∀ e, D.sig (encE e) = sig e) ∧
      D.dfs (lim - 1) (encV ((T.restricted a b σ).right (σ.num q0))) (sig (σ.num q0))
        (1 <<< encV ((T.restricted a b σ).right (σ.num q0))) [encE (σ.num q0)]
        (D.step [] (encE (σ.num q0))) = true ∧
      ∀ (W : List (E × T.V)) (aux : List ℕ),
        D.ok ((W.map fun st => encE st.1).reverse) aux = true → WalkBoundRest σ lim sys W)
    (hshort : ∀ q0, B q0 → ty q0 ≤ ty (T.nb c q0) → ∃ D : SearchData,
      Encodes (T.restricted a b σ).toMultigraph D encV encE
        ((T.restricted a b σ).left (σ.num q0))
        (fun e => ty q0 ≤ ty (σ.dart e) ∧ ty q0 ≤ ty (T.nb c (σ.dart e))) ∧
      (∀ e, D.sig (encE e) = if e = σ.num q0 then 1 else 0) ∧
      D.dfs (lim - sys - 1) (encV ((T.restricted a b σ).right (σ.num q0))) 1
        (1 <<< encV ((T.restricted a b σ).right (σ.num q0))) [encE (σ.num q0)]
        (D.step [] (encE (σ.num q0))) = true ∧
      ∀ (W : List (E × T.V)) (aux : List ℕ),
        D.ok ((W.map fun st => encE st.1).reverse) aux = true → ShortOK σ W)
    (hsys : sys ≤ lim + 1) {g : ℕ}
    (hgirth : ∀ α : E → ZMod 2, (T.restricted a b σ).toMultigraph.bd α = 0 → α ≠ 0 →
      g ≤ (Finset.univ.filter fun e => α e ≠ 0).card)
    (hlim : lim < sys + 2 * g)
    (x : T.Q → ZMod 2) (hx : x ∈ T.homologicalCode.cycles) (hnb : x ∉ T.resBoundaries c) :
    lim < T.homologicalCode.chainWeight x := by
  classical
  set S := T.restricted a b σ with hS
  have hresnb : ∀ (y : T.Q → ZMod 2) (q : T.Q), T.res c y q ≠ 0 →
      T.res c y (T.nb c q) ≠ 0 := fun y q hq => by
    rwa [σ.res_eq_chain_num, σ.num_nb, ← σ.res_eq_chain_num]
  -- an indecomposable restricted cycle through a dart of least type is a closed
  -- walk through edges of at least that type
  have walk : ∀ y : T.Q → ZMod 2, y ∈ T.resCycles c →
      (∀ α : E → ZMod 2, S.bd α = 0 → (∀ e, α e ≠ 0 → σ.chain y e ≠ 0) →
        α = 0 ∨ α = σ.chain y) →
      ∀ q0, T.res c y q0 ≠ 0 → (∀ q, T.res c y q ≠ 0 → ty q0 ≤ ty q) →
      ∃ (p : List (E × T.V)) (e' : E),
        S.toMultigraph.IsWalk (S.right (σ.num q0)) (p ++ [(e', S.left (σ.num q0))]) ∧
        (S.left (σ.num q0) :: S.right (σ.num q0) :: p.map Prod.snd).Nodup ∧
        ((σ.num q0 :: p.map Prod.fst) ++ [e']).Nodup ∧
        Multigraph.chainOf ((σ.num q0, S.right (σ.num q0)) :: p ++ [(e', S.left (σ.num q0))]) =
          σ.chain y ∧
        ∀ st ∈ (σ.num q0, S.right (σ.num q0)) :: p ++ [(e', S.left (σ.num q0))],
          ty q0 ≤ ty (σ.dart st.1) ∧ ty q0 ≤ ty (T.nb c (σ.dart st.1)) := by
    intro y hy hind q0 hres hmin
    have hbd : S.bd (σ.chain y) = 0 := (bd_chain_eq_zero_iff σ hac hbc hab y).2 hy
    have he0 : σ.chain y (σ.num q0) ≠ 0 := by rwa [← σ.res_eq_chain_num]
    obtain ⟨p, e', hW, hvn, hen, hch⟩ := S.toMultigraph.exists_closed_walk_of_indecomposable
      hbd hind he0 (restricted_left_ne_right σ hab _ _)
    refine ⟨p, e', hW.2, hvn, hen, hch, fun st hst => ?_⟩
    have hWe : ((σ.num q0, S.right (σ.num q0)) :: p ++ [(e', S.left (σ.num q0))]).map Prod.fst =
        (σ.num q0 :: p.map Prod.fst) ++ [e'] := by simp
    have hmem : st.1 ∈ ((σ.num q0, S.right (σ.num q0)) :: p ++
        [(e', S.left (σ.num q0))]).map Prod.fst := List.mem_map.2 ⟨st, hst, rfl⟩
    have hne : σ.chain y st.1 ≠ 0 := by
      rw [← hch, Multigraph.chainOf_apply_of_nodup (hWe ▸ hen), ite_eq_left hmem]
      exact one_ne_zero
    have hd : T.res c y (σ.dart st.1) ≠ 0 := by
      rwa [σ.res_eq_chain_num, σ.num_dart]
    exact ⟨hmin _ hd, hmin _ (hresnb y _ hd)⟩
  -- an indecomposable nontrivial restricted cycle through a base dart is seen by
  -- the first search
  have core : ∀ y : T.Q → ZMod 2, y ∈ T.resCycles c → y ∉ T.resBoundaries c →
      T.resWeight c y ≤ lim →
      (∀ α : E → ZMod 2, S.bd α = 0 → (∀ e, α e ≠ 0 → σ.chain y e ≠ 0) →
        α = 0 ∨ α = σ.chain y) →
      ∀ q0, B q0 → T.res c y q0 ≠ 0 → (∀ q, T.res c y q ≠ 0 → ty q0 ≤ ty q) →
      ∃ W : List (E × T.V), (W.map Prod.fst).Nodup ∧ Multigraph.chainOf W = σ.chain y ∧
        W.length = T.resWeight c y ∧ WalkBoundRest σ lim sys W := by
    intro y hy hynb hyw hind q0 hq0 hres hmin
    have hbd : S.bd (σ.chain y) = 0 := (bd_chain_eq_zero_iff σ hac hbc hab y).2 hy
    obtain ⟨p, e', hW2, hvn, hen, hch, hallow⟩ := walk y hy hind q0 hres hmin
    set e0 := σ.num q0 with he0def
    set W : List (E × T.V) := (e0, S.right e0) :: p ++ [(e', S.left e0)] with hWdef
    have hWe : W.map Prod.fst = (e0 :: p.map Prod.fst) ++ [e'] := by simp [hWdef]
    have hnd : (W.map Prod.fst).Nodup := hWe ▸ hen
    have hlen : W.length = T.resWeight c y := by
      rw [σ.resWeight_eq_card, ← hch, Multigraph.card_support_chainOf hnd]
    have hsig : walkSig sig W ≠ 0 := by
      have hex : ∃ i, sigBit sig i (σ.chain y) ≠ 0 := by
        by_contra hno
        push Not at hno
        obtain ⟨t, ht⟩ := C.exists_faceBd_eq (bd_faceBd σ hac hbc) hsigF hbd hno
        exact hynb ((mem_resBoundaries_iff (a := a) (b := b) σ y).2 ⟨t, ht⟩)
      obtain ⟨i, hi⟩ := hex
      exact walkSig_ne_zero_of_sigBit sig (hch ▸ hi)
    obtain ⟨D, hEnc, hDsig, hdfs, hok⟩ := hsearch q0 hq0 (hmin _ (hresnb y q0 hres))
    have hDs : (fun e => D.sig (encE e)) = sig := funext hDsig
    have hvn' := List.nodup_cons.1 hvn
    have hvn'' := List.nodup_cons.1 hvn'.2
    have hWlen : W.length = p.length + 2 := by simp [hWdef]
    have hsig' : sig e0 ^^^ walkSig sig (p ++ [(e', S.left e0)]) ≠ 0 := hsig
    obtain ⟨aux', this⟩ := hEnc.dfs_sound (lim - 1) (S.right e0) (sig e0) _ [encE e0] _ p e'
      hdfs hW2 (fun st hst => hallow st (List.mem_cons_of_mem _ hst)) hvn''.2
      (fun u hu => ⟨fun h => hvn'.1 (h ▸ List.mem_cons_of_mem _ hu), by
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
        exact decide_eq_false fun h => hvn''.1 (hEnc.encV_injective h ▸ hu)⟩)
      (by omega) (by rw [hDs]; exact hsig')
    refine ⟨W, hnd, hch, hlen, hok W aux' ?_⟩
    simpa [hWdef] using this
  -- a decomposable restricted cycle splits into a nontrivial one and a nonzero one
  have split : ∀ y : T.Q → ZMod 2, y ∉ T.resBoundaries c → ∀ α : E → ZMod 2,
      S.bd (σ.chain y) = 0 → S.bd α = 0 → (∀ e, α e ≠ 0 → σ.chain y e ≠ 0) → α ≠ 0 →
      α ≠ σ.chain y →
      ∃ u v : T.Q → ZMod 2, u ∈ T.resCycles c ∧ u ∉ T.resBoundaries c ∧ v ∈ T.resCycles c ∧
        σ.chain v ≠ 0 ∧ T.resWeight c u + T.resWeight c v = T.resWeight c y ∧
        ∀ e, σ.chain u e ≠ 0 → σ.chain y e ≠ 0 := by
    intro y hynb α hbdy hbdα hsub hα0 hαy
    obtain ⟨β, hβ⟩ : ∃ β, β = σ.chain y + α := ⟨_, rfl⟩
    have hβ0 : β ≠ 0 := fun h => hαy (funext fun e =>
      (CharTwo.add_eq_zero.1 (congrFun (hβ ▸ h) e)).symm)
    have hbdβ : S.bd β = 0 := by rw [hβ, map_add, hbdy, hbdα, add_zero]
    have hsubβ : ∀ e, β e ≠ 0 → σ.chain y e ≠ 0 := by
      intro e he
      have := hsub e
      rw [hβ, Pi.add_apply] at he
      generalize σ.chain y e = g at this he ⊢
      generalize α e = a' at this he
      revert g a'
      decide
    have hcα : σ.chain (σ.lift α) = α := σ.chain_lift α
    have hcβ : σ.chain (σ.lift β) = β := σ.chain_lift β
    have hmα : σ.lift α ∈ T.resCycles c :=
      (bd_chain_eq_zero_iff σ hac hbc hab _).1 (by rw [hcα]; exact hbdα)
    have hmβ : σ.lift β ∈ T.resCycles c :=
      (bd_chain_eq_zero_iff σ hac hbc hab _).1 (by rw [hcβ]; exact hbdβ)
    have hw : T.resWeight c (σ.lift α) + T.resWeight c (σ.lift β) = T.resWeight c y := by
      rw [σ.resWeight_eq_card, σ.resWeight_eq_card, σ.resWeight_eq_card, hcα, hcβ, hβ]
      exact card_support_add_of_sub hsub
    by_cases hαb : σ.lift α ∈ T.resBoundaries c
    · refine ⟨σ.lift β, σ.lift α, hmβ, fun hβb => hynb ?_, hmα, by rw [hcα]; exact hα0,
        by rw [add_comm]; exact hw, by rw [hcβ]; exact hsubβ⟩
      obtain ⟨t1, ht1⟩ := (mem_resBoundaries_iff (a := a) (b := b) σ _).1 hαb
      obtain ⟨t2, ht2⟩ := (mem_resBoundaries_iff (a := a) (b := b) σ _).1 hβb
      refine (mem_resBoundaries_iff (a := a) (b := b) σ y).2 ⟨t1 + t2, ?_⟩
      rw [map_add, ← ht1, ← ht2, hcα, hcβ, hβ]
      funext e
      have h3 : ∀ g a' : ZMod 2, g = a' + (g + a') := by decide
      exact h3 _ _
    · exact ⟨σ.lift α, σ.lift β, hmα, hαb, hmβ, by rw [hcβ]; exact hβ0, hw,
        by rw [hcα]; exact hsub⟩
  have pos_of_ne : ∀ v : T.Q → ZMod 2, σ.chain v ≠ 0 → 0 < T.resWeight c v := fun v hv => by
    rw [σ.resWeight_eq_card]
    obtain ⟨e, he⟩ := Function.ne_iff.1 hv
    exact Finset.card_pos.2 ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
  have res_ne : ∀ y : T.Q → ZMod 2, y ∉ T.resBoundaries c → T.res c y ≠ 0 := fun y hy h =>
    hy (le_sup_right (a := T.chk c) (LinearMap.mem_ker.2 h))
  -- the restricted systole
  have sysL : ∀ n, ∀ y : T.Q → ZMod 2, T.resWeight c y = n → y ∈ T.resCycles c →
      y ∉ T.resBoundaries c → sys ≤ n := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hyn hy hynb
      by_contra hlt
      rw [not_le] at hlt
      obtain ⟨ψ, hψ, q0, hq0, hq0res, hq0min⟩ := exists_isAut_res_min ty hB (res_ne y hynb)
      have hy' : y ∘ ψ ∈ T.resCycles c := hψ.comp_mem_resCycles hy
      have hy'nb : y ∘ ψ ∉ T.resBoundaries c := fun h =>
        hynb (hψ.comp_mem_resBoundaries_iff.1 h)
      have hy'n : T.resWeight c (y ∘ ψ) = n := (hψ.resWeight_comp c y).trans hyn
      have hbdy' := (bd_chain_eq_zero_iff σ hac hbc hab (y ∘ ψ)).2 hy'
      obtain ⟨W, -, -, hlen, hWok⟩ := core (y ∘ ψ) hy' hy'nb (by omega)
        (fun α hbdα hsub => by
          by_contra hno
          rw [not_or] at hno
          obtain ⟨u, v, hu, hunb, -, hv0, huv, -⟩ :=
            split (y ∘ ψ) hy'nb α hbdy' hbdα hsub hno.1 hno.2
          have hvpos := pos_of_ne v hv0
          have := ih (T.resWeight c u) (by omega) u rfl hu hunb
          omega) q0 hq0 hq0res hq0min
      have := hWok.1
      omega
  -- the main bound
  by_contra hle
  rw [not_lt] at hle
  -- a nontrivial cycle with the fewest edges inside the restriction of `x`
  have hex : ∃ n, ∃ u, T.NontrivialIn c x u ∧ T.resWeight c u = n :=
    ⟨_, x, ⟨T.cycles_le_resCycles c hx, hnb, fun _ h => h⟩, rfl⟩
  obtain ⟨u, hu, hun⟩ := Nat.find_spec hex
  have humin : ∀ v, T.NontrivialIn c x v → T.resWeight c u ≤ T.resWeight c v := fun v hv => by
    rw [hun]
    exact Nat.find_min' hex ⟨v, hv, rfl⟩
  obtain ⟨ψ, hψ, q0, hq0, hq0res, hq0min⟩ := exists_isAut_res_min ty hB (res_ne u hu.2.1)
  have hx' : x ∘ ψ ∈ T.homologicalCode.cycles := hψ.comp_mem_cycles hx
  have hx'r : x ∘ ψ ∈ T.resCycles c := T.cycles_le_resCycles c hx'
  have hw' : T.homologicalCode.chainWeight (x ∘ ψ) = T.homologicalCode.chainWeight x :=
    IsAut.chainWeight_comp ψ x
  have hrw : T.resWeight c (x ∘ ψ) ≤ T.homologicalCode.chainWeight (x ∘ ψ) :=
    T.resWeight_le_chainWeight c (x ∘ ψ)
  have hu' : T.NontrivialIn c (x ∘ ψ) (u ∘ ψ) := hu.comp hψ
  have hu'min : ∀ v, T.NontrivialIn c (x ∘ ψ) v →
      T.resWeight c (u ∘ ψ) ≤ T.resWeight c v := by
    intro v hv
    have h1 := hv.comp hψ.symm
    have h2 : (x ∘ ψ) ∘ ψ.symm = x := by
      funext q
      simp
    rw [h2] at h1
    have h3 := humin _ h1
    rw [hψ.symm.resWeight_comp] at h3
    rw [hψ.resWeight_comp]
    exact h3
  have hsub' : ∀ e, σ.chain (u ∘ ψ) e ≠ 0 → σ.chain (x ∘ ψ) e ≠ 0 := fun e he => by
    have := hu'.2.2 (σ.dart e) (by rwa [σ.res_eq_chain_num, σ.num_dart])
    rwa [σ.res_eq_chain_num, σ.num_dart] at this
  have hbdu' := (bd_chain_eq_zero_iff σ hac hbc hab (u ∘ ψ)).2 hu'.1
  have hbdx' := (bd_chain_eq_zero_iff σ hac hbc hab (x ∘ ψ)).2 hx'r
  have hule : T.resWeight c (u ∘ ψ) ≤ T.resWeight c (x ∘ ψ) := by
    rw [σ.resWeight_eq_card, σ.resWeight_eq_card]
    exact Finset.card_le_card fun e he => by
      rw [Finset.mem_filter] at he ⊢
      exact ⟨he.1, hsub' e he.2⟩
  obtain ⟨W, hnd, hch, hlen, hWok⟩ := core (u ∘ ψ) hu'.1 hu'.2.1 (by omega)
    (fun α hbdα hsub => by
      by_contra hno
      rw [not_or] at hno
      obtain ⟨u1, v1, hu1, hu1nb, -, hv0, huv, hu1sub⟩ :=
        split (u ∘ ψ) hu'.2.1 α hbdu' hbdα hsub hno.1 hno.2
      have hvpos := pos_of_ne v1 hv0
      have := hu'min u1 ⟨hu1, hu1nb, fun q hq => by
        rw [σ.res_eq_chain_num] at hq ⊢
        exact hsub' _ (hu1sub _ hq)⟩
      omega) q0 hq0 hq0res hq0min
  -- the rest of the restriction
  obtain ⟨β, hβdef⟩ : ∃ β, β = σ.chain (x ∘ ψ) + Multigraph.chainOf W := ⟨_, rfl⟩
  have hWsub : ∀ e, Multigraph.chainOf W e ≠ 0 → σ.chain (x ∘ ψ) e ≠ 0 := fun e he =>
    hsub' e (by rw [← hch]; exact he)
  have hchx : σ.chain (x ∘ ψ) = Multigraph.chainOf W + β := by
    funext e
    rw [hβdef, Pi.add_apply, Pi.add_apply]
    have h3 : ∀ g w : ZMod 2, g = w + (g + w) := by decide
    exact h3 _ _
  have hdis : ∀ e, Multigraph.chainOf W e ≠ 0 → β e = 0 := by
    intro e he
    have h1 := hWsub e he
    rw [hβdef, Pi.add_apply]
    generalize σ.chain (x ∘ ψ) e = g at h1 ⊢
    generalize Multigraph.chainOf W e = w at he ⊢
    revert g w
    decide
  have hbdβ : S.bd β = 0 := by rw [hβdef, map_add, hbdx', hch, hbdu', add_zero]
  have hcardβ : W.length + (Finset.univ.filter fun e => β e ≠ 0).card =
      T.resWeight c (x ∘ ψ) := by
    have h1 := card_support_add_of_sub hWsub
    rw [Multigraph.card_support_chainOf hnd, ← hβdef] at h1
    rw [σ.resWeight_eq_card, ← h1]
  have hsysW := hWok.1
  have hRest : β ≠ 0 → RestOK σ β := by
    intro hβ0
    have hcv : σ.chain (σ.lift β) = β := σ.chain_lift β
    have hv : σ.lift β ∈ T.resCycles c :=
      (bd_chain_eq_zero_iff σ hac hbc hab _).1 (by rw [hcv]; exact hbdβ)
    have hvres : T.res c (σ.lift β) ≠ 0 := by
      obtain ⟨e, he⟩ := Function.ne_iff.1 hβ0
      intro h0
      have := σ.res_eq_chain_num (σ.lift β) (σ.dart e)
      rw [h0, σ.num_dart, hcv] at this
      exact he this.symm
    obtain ⟨ψ2, hψ2, q1, hq1, hq1res, hq1min⟩ := exists_isAut_res_min ty hB hvres
    obtain ⟨v, hvdef⟩ : ∃ v, v = σ.lift β ∘ ψ2 := ⟨_, rfl⟩
    rw [← hvdef] at hq1res hq1min
    have hv' : v ∈ T.resCycles c := hvdef ▸ hψ2.comp_mem_resCycles hv
    have hbdv := (bd_chain_eq_zero_iff σ hac hbc hab v).2 hv'
    have hvcard : (Finset.univ.filter fun e => σ.chain v e ≠ 0).card =
        (Finset.univ.filter fun e => β e ≠ 0).card := by
      rw [← σ.resWeight_eq_card, hvdef, hψ2.resWeight_comp, σ.resWeight_eq_card, hcv]
    -- fewer than `2 g` edges: indecomposable
    have hindv : ∀ α : E → ZMod 2, S.bd α = 0 → (∀ e, α e ≠ 0 → σ.chain v e ≠ 0) →
        α = 0 ∨ α = σ.chain v := by
      intro α hbdα hsub
      by_contra hno
      rw [not_or] at hno
      have h1 := card_support_add_of_sub hsub
      have h2 := hgirth α hbdα hno.1
      have h3 := hgirth (σ.chain v + α) (by rw [map_add, hbdv, hbdα, add_zero])
        (fun h => hno.2 (funext fun e => (CharTwo.add_eq_zero.1 (congrFun h e)).symm))
      omega
    obtain ⟨p, e', hW2, hvn, hen, hch2, hallow⟩ := walk v hv' hindv q1 hq1res hq1min
    set e1 := σ.num q1 with he1def
    set W2 : List (E × T.V) := (e1, S.right e1) :: p ++ [(e', S.left e1)] with hW2def
    have hWe : W2.map Prod.fst = (e1 :: p.map Prod.fst) ++ [e'] := by simp [hW2def]
    have hnd2 : (W2.map Prod.fst).Nodup := hWe ▸ hen
    have hlen2 : W2.length = (Finset.univ.filter fun e => β e ≠ 0).card := by
      rw [← hvcard, ← hch2, Multigraph.card_support_chainOf hnd2]
    obtain ⟨D, hEnc, hDsig, hdfs, hok⟩ := hshort q1 hq1 (hq1min _ (hresnb v q1 hq1res))
    have hvn' := List.nodup_cons.1 hvn
    have hvn'' := List.nodup_cons.1 hvn'.2
    have hWlen : W2.length = p.length + 2 := by simp [hW2def]
    have hen' : (e1 :: (p.map Prod.fst ++ [e'])).Nodup := hen
    have hsig0 : walkSig (fun e => D.sig (encE e)) (p ++ [(e', S.left e1)]) = 0 := by
      refine walkSig_eq_zero _ _ fun st hst => ?_
      rw [hDsig]
      refine ite_eq_right fun h => (List.nodup_cons.1 hen').1 ?_
      have h' : st.1 = e1 := h
      rw [← h']
      simpa using List.mem_map_of_mem (f := Prod.fst) hst
    obtain ⟨aux', this⟩ := hEnc.dfs_sound (lim - sys - 1) (S.right e1) 1 _ [encE e1] _ p e'
      hdfs hW2 (fun st hst => hallow st (List.mem_cons_of_mem _ hst)) hvn''.2
      (fun u hu => ⟨fun h => hvn'.1 (h ▸ List.mem_cons_of_mem _ hu), by
        rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
        exact decide_eq_false fun h => hvn''.1 (hEnc.encV_injective h ▸ hu)⟩)
      (by omega) (by rw [hsig0]; decide)
    obtain ⟨heven2, qc, hqc⟩ := hok W2 aux' (by simpa [hW2def] using this)
    rw [hlen2] at heven2 hqc
    refine ⟨heven2, ψ2 qc, fun e he => ?_⟩
    -- both ends of every edge of the walk are near `qc`
    have hboth : ∀ q, T.res c v q ≠ 0 →
        T.Ball c ((Finset.univ.filter fun e => β e ≠ 0).card / 4) (T.vtx c qc) (T.vtx c q) ∧
        T.Ball c ((Finset.univ.filter fun e => β e ≠ 0).card / 4) (T.vtx c qc)
          (T.vtx c (T.nb c q)) := by
      intro q hq
      rw [σ.res_eq_chain_num, ← hch2] at hq
      obtain ⟨h1, h2⟩ := hqc _ hq
      rcases σ.dart_num q with h | h
      · rw [h] at h1 h2
        exact ⟨h1, h2⟩
      · rw [h] at h1 h2
        rw [T.nb_nb] at h2
        exact ⟨h2, h1⟩
    have hq2 : T.res c v (ψ2.symm (σ.dart e)) ≠ 0 := by
      rw [hvdef, res_comp_aut hψ2, Equiv.apply_symm_apply, σ.res_eq_chain_num, σ.num_dart, hcv]
      exact he
    obtain ⟨h1, h2⟩ := hboth _ hq2
    have h1' := ball_comp_aut hψ2 _ _ h1
    have h2' := ball_comp_aut hψ2 _ _ h2
    rw [Equiv.apply_symm_apply] at h1'
    rw [hψ2 c, Equiv.apply_symm_apply] at h2'
    exact ⟨h1', h2'⟩
  have := hWok.2 (x ∘ ψ) β ((mem_cycles_iff c).1 hx').2 hnd hchx hdis hRest
  omega

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
