module

public import Mathlib.Tactic
public import Batteries.Data.Nat.Bitwise.Lemmas

/-!
# Walks and even chains in a multigraph

A `Multigraph V E` gives every edge two ends. A walk is a list of steps
`(e, v)`: along the edge `e` to the vertex `v`. This file relates walks to
`𝔽₂`-chains of edges:

* `bd_chainOf`: the chain of a walk has boundary its two end points; the chain
  of a closed walk is even (every vertex has even degree);
* `exists_closed_walk_of_indecomposable`: an even chain with no proper nonzero
  even subchain is the chain of a closed walk through any of its edges which
  visits no vertex twice and uses no edge twice.

The second statement is what reduces a search over cycle chains to a search
over simple closed walks.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators

/-- A multigraph: every edge has a left end and a right end. The names carry
no orientation; they only tell the two ends apart. -/
structure Multigraph (V E : Type) where
  /-- One end of an edge. -/
  left : E → V
  /-- The other end of an edge. -/
  right : E → V

/-- The vertex at which a walk from `a` ends. -/
def walkEnd {V E : Type} : V → List (E × V) → V
  | a, [] => a
  | _, st :: p => walkEnd st.2 p

namespace Multigraph

variable {V E : Type} (G : Multigraph V E)

/-- The edge `e` joins the vertices `a` and `v`. -/
def Joins (e : E) (a v : V) : Prop :=
  (G.left e = a ∧ G.right e = v) ∨ (G.left e = v ∧ G.right e = a)

/-- `p` is a walk from `a`: each step `(e, v)` goes along `e` from the current
vertex to `v`. -/
def IsWalk : V → List (E × V) → Prop
  | _, [] => True
  | a, st :: p => G.Joins st.1 a st.2 ∧ IsWalk st.2 p

@[simp] theorem isWalk_nil (a : V) : G.IsWalk a [] := trivial

@[simp] theorem isWalk_cons (a : V) (st : E × V) (p : List (E × V)) :
    G.IsWalk a (st :: p) ↔ G.Joins st.1 a st.2 ∧ G.IsWalk st.2 p := Iff.rfl

theorem walkEnd_append (a : V) (p p' : List (E × V)) :
    walkEnd a (p ++ p') = walkEnd (walkEnd a p) p' := by
  induction p generalizing a with
  | nil => rfl
  | cons st p ih => exact ih st.2

theorem isWalk_append (a : V) (p p' : List (E × V)) :
    G.IsWalk a (p ++ p') ↔ G.IsWalk a p ∧ G.IsWalk (walkEnd a p) p' := by
  induction p generalizing a with
  | nil => simp [walkEnd]
  | cons st p ih => simp only [List.cons_append, isWalk_cons, ih, walkEnd, and_assoc]

theorem walkEnd_mem {a : V} {p : List (E × V)} (hp : p ≠ []) :
    walkEnd a p ∈ p.map Prod.snd := by
  induction p generalizing a with
  | nil => exact absurd rfl hp
  | cons st p ih =>
    rcases p with _ | ⟨st', p'⟩
    · simp [walkEnd]
    · exact List.mem_cons_of_mem _ (ih (a := st.2) (List.cons_ne_nil _ _))

/-! ## The chain of a walk -/

section Chain

variable [DecidableEq E]

/-- The chain of a walk: every edge with the parity of the number of times
the walk uses it. -/
def chainOf (p : List (E × V)) : E → ZMod 2 := fun e => ((p.map Prod.fst).count e : ℕ)

omit G in
@[simp] theorem chainOf_nil : chainOf ([] : List (E × V)) = 0 := by
  funext e
  simp [chainOf]

omit G in
theorem chainOf_append (p p' : List (E × V)) : chainOf (p ++ p') = chainOf p + chainOf p' := by
  funext e
  simp [chainOf, List.count_append]

omit G in
theorem chainOf_cons (st : E × V) (p : List (E × V)) :
    chainOf (st :: p) = Pi.single st.1 1 + chainOf p := by
  funext e
  by_cases h : st.1 = e
  · subst h
    simp [chainOf, add_comm]
  · simp [chainOf, h, Ne.symm h]

omit G in
/-- The chain of a walk without repeated edges is the indicator of its
edges. -/
theorem chainOf_apply_of_nodup {p : List (E × V)} (hp : (p.map Prod.fst).Nodup) (e : E) :
    chainOf p e = if e ∈ p.map Prod.fst then 1 else 0 := by
  unfold chainOf
  split_ifs with h
  · rw [List.count_eq_one_of_mem hp h, Nat.cast_one]
  · rw [List.count_eq_zero_of_not_mem h, Nat.cast_zero]

omit G in
/-- An edge on which the chain of a walk is nonzero is an edge of the walk. -/
theorem mem_of_chainOf_ne_zero {p : List (E × V)} {e : E} (h : chainOf p e ≠ 0) :
    e ∈ p.map Prod.fst := by
  by_contra hne
  exact h (by simp [chainOf, List.count_eq_zero_of_not_mem hne])

end Chain

/-! ## Boundaries -/

section Boundary

variable [Fintype E] [DecidableEq V]

/-- The boundary of a chain of edges: the parity of the degree of every
vertex. -/
def bd : (E → ZMod 2) →ₗ[ZMod 2] (V → ZMod 2) where
  toFun γ v := ∑ e, γ e * ((if G.left e = v then 1 else 0) + if G.right e = v then 1 else 0)
  map_add' γ γ' := by
    ext v
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  map_smul' r γ := by
    ext v
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum, mul_assoc]

theorem bd_apply (γ : E → ZMod 2) (v : V) :
    G.bd γ v = ∑ e, γ e * ((if G.left e = v then 1 else 0) + if G.right e = v then 1 else 0) :=
  rfl

variable [DecidableEq E]

/-- The boundary of a single edge joining `a` and `v`. -/
theorem bd_single_of_joins {e : E} {a v : V} (h : G.Joins e a v) :
    G.bd (Pi.single e 1) = Pi.single a 1 + Pi.single v 1 := by
  funext w
  rw [bd_apply, Finset.sum_eq_single e (fun e' _ he' => by simp [he'])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [Pi.single_eq_same, one_mul, Pi.add_apply, Pi.single_apply]
  rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [h1, h2, eq_comm]
  · simp only [h1, h2, eq_comm, add_comm]

/-- The boundary of the chain of a walk is the sum of its two end points; in
particular the chain of a closed walk is even. -/
theorem bd_chainOf {a : V} {p : List (E × V)} (hp : G.IsWalk a p) :
    G.bd (chainOf p) = Pi.single a 1 + Pi.single (walkEnd a p) 1 := by
  have h3 : ∀ x y z : ZMod 2, x + y + (y + z) = x + z := by decide
  induction p generalizing a with
  | nil =>
    funext w
    simp [walkEnd, CharTwo.add_self_eq_zero]
  | cons st p ih =>
    obtain ⟨hj, hp'⟩ := hp
    rw [chainOf_cons, map_add, G.bd_single_of_joins hj, ih hp']
    funext w
    exact h3 _ _ _

/-- **Indecomposable even chains are simple closed walks.** Let `γ` be an even
chain (every vertex has even degree) with no proper nonzero even subchain,
and `e0` an edge of `γ` that is not a loop. Then `γ` is the chain of a closed
walk that starts along `e0`, visits no vertex twice and uses no edge twice. -/
theorem exists_closed_walk_of_indecomposable [Finite V] {γ : E → ZMod 2}
    (hγ : G.bd γ = 0)
    (hind : ∀ α : E → ZMod 2, G.bd α = 0 → (∀ e, α e ≠ 0 → γ e ≠ 0) → α = 0 ∨ α = γ)
    {e0 : E} (he0 : γ e0 ≠ 0) (hne : G.left e0 ≠ G.right e0) :
    ∃ (p : List (E × V)) (e' : E),
      G.IsWalk (G.left e0) ((e0, G.right e0) :: p ++ [(e', G.left e0)]) ∧
      (G.left e0 :: G.right e0 :: p.map Prod.snd).Nodup ∧
      ((e0 :: p.map Prod.fst) ++ [e']).Nodup ∧
      chainOf ((e0, G.right e0) :: p ++ [(e', G.left e0)]) = γ := by
  classical
  cases nonempty_fintype V
  set s := G.left e0 with hs
  set v0 := G.right e0 with hv0
  have hone : ∀ u : ZMod 2, u ≠ 0 → u = 1 := by decide
  -- a closed walk inside `γ` using some edge exactly once has chain `γ`
  have hclosed : ∀ (a : V) (W : List (E × V)), G.IsWalk a W → walkEnd a W = a →
      (W.map Prod.fst).Nodup → W ≠ [] → (∀ e ∈ W.map Prod.fst, γ e ≠ 0) → chainOf W = γ := by
    intro a W hW hend hnd hW0 hsub
    have hbd : G.bd (chainOf W) = 0 := by
      rw [G.bd_chainOf hW, hend]
      funext w
      exact CharTwo.add_self_eq_zero _
    refine (hind _ hbd fun e he => hsub e (mem_of_chainOf_ne_zero he)).resolve_left fun h0 => ?_
    obtain ⟨st, W', rfl⟩ := List.exists_cons_of_ne_nil hW0
    have := congrFun h0 st.1
    rw [chainOf_apply_of_nodup hnd, ite_eq_left (by simp)] at this
    exact one_ne_zero this
  -- extend a path inside `γ` until it closes up
  have key : ∀ n (p : List (E × V)), Fintype.card V ≤ p.length + n →
      G.IsWalk s ((e0, v0) :: p) → (∀ e ∈ e0 :: p.map Prod.fst, γ e ≠ 0) →
      (s :: v0 :: p.map Prod.snd).Nodup → (e0 :: p.map Prod.fst).Nodup →
      ∃ (p : List (E × V)) (e' : E),
        G.IsWalk s ((e0, v0) :: p ++ [(e', s)]) ∧
        (s :: v0 :: p.map Prod.snd).Nodup ∧
        ((e0 :: p.map Prod.fst) ++ [e']).Nodup ∧
        chainOf ((e0, v0) :: p ++ [(e', s)]) = γ := by
    intro n
    induction n with
    | zero =>
      intro p hcard _ _ hvn _
      have := hvn.length_le_card
      simp only [List.length_cons, List.length_map] at this
      omega
    | succ n ih =>
      intro p hcard hW hsub hvn hen
      set P : List (E × V) := (e0, v0) :: p with hP
      have hPe : P.map Prod.fst = e0 :: p.map Prod.fst := rfl
      have hPv : P.map Prod.snd = v0 :: p.map Prod.snd := rfl
      set vm := walkEnd s P with hvm
      have hvmP : vm ∈ P.map Prod.snd := walkEnd_mem (List.cons_ne_nil _ _)
      have hvms : vm ≠ s := fun h => (List.nodup_cons.1 hvn).1 (h ▸ hPv ▸ hvmP)
      -- the degree of `vm` in `γ + chainOf P` is odd
      have hodd : G.bd (γ + chainOf P) vm ≠ 0 := by
        rw [map_add, hγ, zero_add, G.bd_chainOf hW, Pi.add_apply, Pi.single_apply,
          Pi.single_apply, ite_eq_right hvms, ite_eq_left rfl, zero_add]
        exact one_ne_zero
      obtain ⟨e', -, he'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hodd
      have he'γ := left_ne_zero_of_mul he'
      have he'inc := right_ne_zero_of_mul he'
      have he'P : e' ∉ P.map Prod.fst := fun hmem => by
        rw [Pi.add_apply, chainOf_apply_of_nodup (hPe ▸ hen), ite_eq_left hmem,
          hone _ (hsub e' (hPe ▸ hmem))] at he'γ
        exact he'γ (by decide)
      have he'γ' : γ e' ≠ 0 := by
        rwa [Pi.add_apply, chainOf_apply_of_nodup (hPe ▸ hen), ite_eq_right he'P, add_zero] at he'γ
      obtain ⟨u, hu⟩ : ∃ u, G.Joins e' vm u := by
        by_cases hl : G.left e' = vm
        · exact ⟨_, Or.inl ⟨hl, rfl⟩⟩
        · by_cases hr : G.right e' = vm
          · exact ⟨_, Or.inr ⟨rfl, hr⟩⟩
          · exact absurd (by rw [ite_eq_right hl, ite_eq_right hr, add_zero]) he'inc
      have hWu : G.IsWalk s (P ++ [(e', u)]) :=
        (G.isWalk_append s P _).2 ⟨hW, hu, trivial⟩
      have hen' : ((e0 :: p.map Prod.fst) ++ [e']).Nodup :=
        List.Nodup.append hen (List.nodup_singleton _) (by
          intro e he he''
          rw [List.mem_singleton] at he''
          exact he'P (hPe ▸ he'' ▸ he))
      by_cases hmem : u ∈ s :: v0 :: p.map Prod.snd
      · rcases List.mem_cons.1 hmem with rfl | hmem'
        · -- the path closes up at `s`
          refine ⟨p, e', hWu, hvn, hen', ?_⟩
          refine hclosed s (P ++ [(e', s)]) hWu ?_ ?_ (by simp) ?_
          · rw [walkEnd_append]
            rfl
          · rw [List.map_append, hPe]
            exact hen'
          · intro e he
            rw [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at he
            rcases he with he | rfl
            · exact hsub e (hPe ▸ he)
            · exact he'γ'
        · -- the path closes up at an inner vertex: a cycle avoiding `e0`
          exfalso
          rw [← hPv, List.mem_map] at hmem'
          obtain ⟨st, hst, rfl⟩ := hmem'
          obtain ⟨l₁, l₂, hsplit⟩ := List.append_of_mem hst
          have hW' : G.IsWalk s (l₁ ++ st :: l₂) := hsplit ▸ hW
          have hWl₂ : G.IsWalk st.2 l₂ := ((G.isWalk_append s l₁ _).1 hW').2.2
          have hendl₂ : walkEnd st.2 l₂ = vm := by
            rw [hvm, hsplit, walkEnd_append]
            rfl
          have hedges : P.map Prod.fst = l₁.map Prod.fst ++ st.1 :: l₂.map Prod.fst := by
            rw [hsplit, List.map_append, List.map_cons]
          have hnd := hPe ▸ hen
          rw [hedges] at hnd
          have hl₂sub : ∀ e ∈ l₂.map Prod.fst, e ∈ P.map Prod.fst := fun e he => by
            rw [hedges]
            exact List.mem_append_right _ (List.mem_cons_of_mem _ he)
          have hcyc := hclosed st.2 (l₂ ++ [(e', st.2)])
            ((G.isWalk_append _ l₂ _).2 ⟨hWl₂, hendl₂ ▸ hu, trivial⟩)
            (by rw [walkEnd_append]; rfl)
            (by
              rw [List.map_append]
              refine List.Nodup.append
                ((List.nodup_cons.1 (List.nodup_append.1 hnd).2.1).2)
                (List.nodup_singleton _) ?_
              intro e he he''
              rw [List.map_singleton, List.mem_singleton] at he''
              have he3 : e = e' := he''
              exact he'P (he3 ▸ hl₂sub e he))
            (by simp)
            (by
              intro e he
              rw [List.map_append, List.mem_append, List.map_singleton,
                List.mem_singleton] at he
              rcases he with he | rfl
              · exact hsub e (hPe ▸ hl₂sub e he)
              · exact he'γ')
          have he0mem := mem_of_chainOf_ne_zero (hcyc ▸ he0)
          rw [List.map_append, List.mem_append, List.map_singleton, List.mem_singleton] at he0mem
          rcases he0mem with he0l₂ | he0e'
          · -- `e0` is the first edge of `P`, so it lies in `l₁ ++ [st]`
            have hdisj := (List.nodup_append.1 hnd)
            rcases l₁ with _ | ⟨hd, l₁'⟩
            · have hst0 : st = (e0, v0) := by
                have := congrArg List.head? hsplit
                simpa [hP] using this.symm
              exact (List.nodup_cons.1 hdisj.2.1).1 (hst0 ▸ he0l₂)
            · have hhd : hd = (e0, v0) := by
                have := congrArg List.head? hsplit
                simpa [hP] using this.symm
              exact hdisj.2.2 e0 (by simp [hhd]) e0
                (List.mem_cons_of_mem _ he0l₂) rfl
          · have he3 : e0 = e' := he0e'
            exact he'P (he3 ▸ hPe ▸ List.mem_cons_self)
      · -- a new vertex: extend the path
        have hmem' : u ∉ P.map Prod.snd := fun h => hmem (List.mem_cons_of_mem _ (hPv ▸ h))
        obtain ⟨p', e'', h1, h2, h3, h4⟩ := ih (p ++ [(e', u)])
          (by rw [List.length_append, List.length_singleton]; omega)
          (by rw [← List.cons_append]; exact hWu)
          (by
            intro e he
            rw [List.map_append, List.map_singleton, ← List.cons_append, List.mem_append,
              List.mem_singleton] at he
            rcases he with he | rfl
            · exact hsub e he
            · exact he'γ')
          (by
            rw [List.map_append, List.map_singleton, ← List.cons_append, ← List.cons_append]
            refine List.Nodup.append hvn (List.nodup_singleton _) ?_
            intro w hw hw'
            rw [List.mem_singleton] at hw'
            have hw3 : w = u := hw'
            exact hmem (hw3 ▸ hw))
          (by rw [List.map_append, List.map_singleton, ← List.cons_append]; exact hen')
        exact ⟨p', e'', h1, h2, h3, h4⟩
  exact key (Fintype.card V) [] (Nat.le_add_left _ _) ⟨Or.inl ⟨rfl, rfl⟩, trivial⟩
    (by simpa using he0) (by simpa using hne) (by simp)

end Boundary

end Multigraph

end Quantum.Stabilizer.ColorSurface
