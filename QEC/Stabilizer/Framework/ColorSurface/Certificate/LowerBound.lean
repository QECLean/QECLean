module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.RestrictedGraph

/-!
# The lower bound for one color from a cycle search

`lt_chainWeight_of_search` is the statement that a finite search certifies:
every zero-syndrome chain whose restriction to the color `c` is not a boundary
has weight more than `lim`. Its hypotheses are

* a tree–cotree certificate for signatures on the restricted lattice `R_c`,
  so that signatures detect the nontrivial cycles;
* automorphisms moving every dart into a base set `B`, and a type `ty` of
  darts that they preserve;
* for every base dart whose type is at most that of the other dart of its
  edge, a search (`SearchData.dfs`) over the simple closed walks through its
  edge, of length at most `lim` and nonzero signature, through edges whose two
  darts have at least its type; it establishes `WalkBound` for each of them.
  A cycle is moved so that a dart of least type on it lies in the base, so it
  is only found from its edges of least type;
* a bound `g` on the girth of `R_c` (every nonzero even chain has at least
  `g` edges), and `lim < sys + g`.

`WalkBound` for a closed walk `W` says that `W` has at least `sys` edges and
that every chain restricting to `W`, with an even number of darts at each
vertex of color `c`, has at least `t` darts on edges with two darts, where
`lim < |W| + t`; by the weight identity such a chain has weight more than
`lim`. Two ways to get it:

* `WalkOK` (`walkBound_of_walkOK`): `m` disjoint sets of vertices of color `c`,
  each closed under the edges of `W` and containing an odd number of them.
  Every such set carries a dart on an edge with two darts
  (`length_le_fullWeight`), so `t = m`.
* nested cuts (`two_mul_le_fullWeight_of_cuts`): sets `N 0 ⊆ … ⊆ N (r-1)`, each
  closed and odd, each containing the neighbors of the previous one. Each is
  left by an edge with two darts, and these edges are distinct, so `t = 2 r`.
  This is the lower bound for a minimum T-join by a packing of odd cuts.

The proof has two steps. First the restricted systole: a restricted cycle
that is not a boundary and has the fewest edges cannot be split into two even
chains, so it is a simple closed walk (`exists_closed_walk_of_indecomposable`),
which the search has seen; hence it has at least `sys` edges. Then, for a
zero-syndrome chain of weight at most `lim < sys + g`, the restriction again
cannot be split, since one part would be a nontrivial cycle with at least
`sys` edges and the other a nonzero even chain with at least `g`, and the
search applies to it.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

/-- What the search establishes for a closed walk `W`: it has at least `sys`
edges, and there are labels on the faces and a list `R` of labels, such that
the two sides of every edge of `W` have the same label, every label of `R`
occurs on an odd number of edges of `W`, and `lim < |W| + |R|`. -/
def WalkOK {V E F : Type} (S : SurfaceGraph V E F) (lim sys : ℕ) (W : List (E × V)) : Prop :=
  sys ≤ W.length ∧ ∃ (lab : F → ℕ) (R : List ℕ), R.Nodup ∧ lim < W.length + R.length ∧
    (∀ st ∈ W, lab (S.faceL st.1) = lab (S.faceR st.1)) ∧
    ∀ r ∈ R, Odd (W.filter fun st => lab (S.faceL st.1) = r).length

namespace ColorTriangulation

variable {T : ColorTriangulation} {c : Fin 3} {E : Type}

/-- **Odd components cost a dart each.** Let `x` have an even number of darts
at every vertex of color `c`, and let its restriction be a closed walk `W`
without repeated edges. If the vertices of color `c` are labelled so that the
two ends of every edge of `W` have the same label, every label carried by an
odd number of edges of `W` is the label of a dart of `x` on an edge with two
darts. -/
theorem length_le_fullWeight [Finite E] [DecidableEq E] (σ : EdgeSection T c E)
    {x : T.Q → ZMod 2}
    (hx : T.push c x = 0) {W : List (E × T.V)} (hnd : (W.map Prod.fst).Nodup)
    (hW : Multigraph.chainOf W = σ.chain x) (lab : T.V → ℕ) {R : List ℕ} (hR : R.Nodup)
    (hcl : ∀ st ∈ W, lab (T.vtx c (σ.dart st.1)) = lab (T.vtx c (T.nb c (σ.dart st.1))))
    (hodd : ∀ r ∈ R, Odd (W.filter fun st => lab (T.vtx c (σ.dart st.1)) = r).length) :
    R.length ≤ T.fullWeight c x := by
  classical
  cases nonempty_fintype E
  have key : ∀ r ∈ R, ∃ q, lab (T.vtx c q) = r ∧ x q ≠ 0 ∧ x (T.nb c q) ≠ 0 := by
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
    have hchain : ∀ e, σ.chain x e = if e ∈ W.map Prod.fst then 1 else 0 := fun e => by
      rw [← hW, Multigraph.chainOf_apply_of_nodup hnd]
    have hedge : ∀ e, (if lab (T.vtx c (σ.dart e)) = r then x (σ.dart e) else 0) +
        (if lab (T.vtx c (T.nb c (σ.dart e))) = r then x (T.nb c (σ.dart e)) else 0) =
        if e ∈ W.map Prod.fst ∧ lab (T.vtx c (σ.dart e)) = r then 1 else 0 := by
      intro e
      have hc := hchain e
      rw [EdgeSection.chain_apply] at hc
      by_cases he : e ∈ W.map Prod.fst
      · obtain ⟨st, hst, rfl⟩ := List.mem_map.1 he
        rw [ite_eq_left he] at hc
        rw [← hcl st hst]
        by_cases hl : lab (T.vtx c (σ.dart st.1)) = r
        · simp only [hl, ite_true, he, and_self, hc]
        · simp only [hl, ite_false, and_false, add_zero]
      · rw [ite_eq_right he] at hc
        have heq := CharTwo.add_eq_zero.1 hc
        have hR0 : (if e ∈ W.map Prod.fst ∧ lab (T.vtx c (σ.dart e)) = r then (1 : ZMod 2)
            else 0) = 0 := ite_eq_right fun h => he h.1
        rw [hR0]
        by_cases hxd : x (σ.dart e) = 0
        · rw [← heq, hxd]
          simp
        · have h1 : lab (T.vtx c (σ.dart e)) ≠ r := fun h => hxd (heq.trans (hno _ h hxd))
          have h2 : lab (T.vtx c (T.nb c (σ.dart e))) ≠ r := fun h =>
            hxd (by simpa only [T.nb_nb] using hno _ h (heq ▸ hxd))
          rw [ite_eq_right h1, ite_eq_right h2, add_zero]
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

/-- The darts of `x` on edges with two darts, at the vertices of a set `P` that
is closed under the edges of the walk and contains an odd number of them, are
odd in number. -/
theorem sum_full_eq_one [Finite E] [DecidableEq E] (σ : EdgeSection T c E) {x : T.Q → ZMod 2}
    (hx : T.push c x = 0) {W : List (E × T.V)} (hnd : (W.map Prod.fst).Nodup)
    (hW : Multigraph.chainOf W = σ.chain x) (P : T.V → Bool)
    (hcl : ∀ st ∈ W, P (T.vtx c (σ.dart st.1)) = P (T.vtx c (T.nb c (σ.dart st.1))))
    (hodd : Odd (W.filter fun st => P (T.vtx c (σ.dart st.1))).length) :
    ∑ q, (if P (T.vtx c q) = true then x q * x (T.nb c q) else 0) = 1 := by
  classical
  cases nonempty_fintype E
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
  have hchain : ∀ e, σ.chain x e = if e ∈ W.map Prod.fst then 1 else 0 := fun e => by
    rw [← hW, Multigraph.chainOf_apply_of_nodup hnd]
  have hval : ∀ u w : ZMod 2, u * (1 + w) + w * (1 + u) = u + w := by decide
  have hval0 : ∀ u : ZMod 2, u * (1 + u) = 0 := by decide
  have hedge : ∀ e,
      (if P (T.vtx c (σ.dart e)) = true then
        x (σ.dart e) * (1 + x (T.nb c (σ.dart e))) else 0) +
      (if P (T.vtx c (T.nb c (σ.dart e))) = true then
        x (T.nb c (σ.dart e)) * (1 + x (T.nb c (T.nb c (σ.dart e)))) else 0) =
      if e ∈ W.map Prod.fst ∧ P (T.vtx c (σ.dart e)) = true then 1 else 0 := by
    intro e
    have hc := hchain e
    rw [EdgeSection.chain_apply] at hc
    rw [T.nb_nb]
    by_cases he : e ∈ W.map Prod.fst
    · obtain ⟨st, hst, rfl⟩ := List.mem_map.1 he
      rw [ite_eq_left he] at hc
      rw [← hcl st hst]
      by_cases hl : P (T.vtx c (σ.dart st.1)) = true
      · rw [ite_eq_left hl, ite_eq_left hl, ite_eq_left ⟨he, hl⟩, hval, hc]
      · rw [ite_eq_right hl, ite_eq_right hl, ite_eq_right fun h => hl h.2, add_zero]
    · rw [ite_eq_right he] at hc
      have heq := CharTwo.add_eq_zero.1 hc
      have hR0 : (if e ∈ W.map Prod.fst ∧ P (T.vtx c (σ.dart e)) = true then (1 : ZMod 2)
          else 0) = 0 := ite_eq_right fun h => he h.1
      rw [hR0, ← heq, hval0]
      simp
  have hcount : (Finset.univ.filter fun e => e ∈ W.map Prod.fst ∧
      P (T.vtx c (σ.dart e)) = true).card =
      (W.filter fun st => P (T.vtx c (σ.dart st.1))).length := by
    have hfm : (W.map Prod.fst).filter (fun e => P (T.vtx c (σ.dart e))) =
        (W.filter fun st => P (T.vtx c (σ.dart st.1))).map Prod.fst := by
      rw [List.filter_map]
      rfl
    rw [← List.length_map (f := Prod.fst), ← hfm,
      ← List.toFinset_card_of_nodup (hnd.filter _)]
    congr 1
    ext e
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
  rw [Finset.sum_boole, hcount, (ZMod.natCast_eq_one_iff_odd).2 hodd] at hzero
  exact (CharTwo.add_eq_zero.1 hzero).symm

/-- A set of vertices of color `c` that is closed under the edges of the walk
and contains an odd number of them is left by an edge carrying two darts. -/
theorem exists_crossing_full_dart [Finite E] [DecidableEq E] (σ : EdgeSection T c E)
    {x : T.Q → ZMod 2} (hx : T.push c x = 0) {W : List (E × T.V)}
    (hnd : (W.map Prod.fst).Nodup) (hW : Multigraph.chainOf W = σ.chain x) (P : T.V → Bool)
    (hcl : ∀ st ∈ W, P (T.vtx c (σ.dart st.1)) = P (T.vtx c (T.nb c (σ.dart st.1))))
    (hodd : Odd (W.filter fun st => P (T.vtx c (σ.dart st.1))).length) :
    ∃ q, P (T.vtx c q) = true ∧ P (T.vtx c (T.nb c q)) = false ∧ x q ≠ 0 ∧
      x (T.nb c q) ≠ 0 := by
  have h1 := sum_full_eq_one σ hx hnd hW P hcl hodd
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

/-- **Nested odd cuts cost a pair of darts each.** Let `N 0 ⊆ N 1 ⊆ … ⊆ N (r-1)`
be sets of vertices of color `c`, each closed under the edges of the walk and
containing an odd number of them, such that every neighbor (in the shrunk
lattice) of a vertex of `N j` lies in `N (j+1)`. Then `x` has at least `r`
edges carrying two darts. -/
theorem two_mul_le_fullWeight_of_cuts [Finite E] [DecidableEq E] (σ : EdgeSection T c E)
    {x : T.Q → ZMod 2} (hx : T.push c x = 0) {W : List (E × T.V)}
    (hnd : (W.map Prod.fst).Nodup) (hW : Multigraph.chainOf W = σ.chain x) (r : ℕ)
    (N : ℕ → T.V → Bool)
    (hcl : ∀ j < r, ∀ st ∈ W,
      N j (T.vtx c (σ.dart st.1)) = N j (T.vtx c (T.nb c (σ.dart st.1))))
    (hodd : ∀ j < r, Odd (W.filter fun st => N j (T.vtx c (σ.dart st.1))).length)
    (hmono : ∀ j, j + 1 < r → ∀ f, N j f = true → N (j + 1) f = true)
    (hnbr : ∀ j, j + 1 < r → ∀ q, N j (T.vtx c q) = true →
      N (j + 1) (T.vtx c (T.nb c q)) = true) :
    2 * r ≤ T.fullWeight c x := by
  classical
  have hmono' : ∀ i j, i ≤ j → j < r → ∀ f, N i f = true → N j f = true := by
    intro i j hij
    induction hij with
    | refl => exact fun _ f h => h
    | step hle ih => exact fun hj f h => hmono _ hj f (ih (by omega) f h)
  have hcross : ∀ j, j < r → ∃ q, N j (T.vtx c q) = true ∧
      N j (T.vtx c (T.nb c q)) = false ∧ x q ≠ 0 ∧ x (T.nb c q) ≠ 0 := fun j hj =>
    exists_crossing_full_dart σ hx hnd hW (N j) (hcl j hj) (hodd j hj)
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  obtain ⟨q0, -⟩ := hcross 0 hr
  have : Nonempty T.Q := ⟨q0⟩
  choose! qf hqf using hcross
  let φ : Fin r × Bool → T.Q := fun p => if p.2 then T.nb c (qf p.1) else qf p.1
  have hφf : ∀ j : Fin r, φ (j, false) = qf j := fun _ => rfl
  have hφt : ∀ j : Fin r, φ (j, true) = T.nb c (qf j) := fun _ => rfl
  have hmem : ∀ p, φ p ∈ Finset.univ.filter fun q => x q ≠ 0 ∧ x (T.nb c q) ≠ 0 := by
    rintro ⟨j, b⟩
    obtain ⟨-, -, h3, h4⟩ := hqf j j.2
    cases b
    · rw [hφf]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h3, h4⟩
    · rw [hφt]
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, h4, by rw [T.nb_nb]; exact h3⟩
  have hin : ∀ (i j : Fin r) (b : Bool), i.val < j.val →
      N j (T.vtx c (φ (i, b))) = true ∧ N j (T.vtx c (T.nb c (φ (i, b)))) = true := by
    intro i j b hij
    obtain ⟨h1, -, -, -⟩ := hqf i i.2
    have ha : N j (T.vtx c (qf i)) = true := hmono' i j hij.le j.2 _ h1
    have hb : N j (T.vtx c (T.nb c (qf i))) = true :=
      hmono' (i + 1) j hij j.2 _ (hnbr i (lt_of_le_of_lt hij j.2) _ h1)
    cases b
    · rw [hφf]
      exact ⟨ha, hb⟩
    · rw [hφt, T.nb_nb]
      exact ⟨hb, ha⟩
  have hout : ∀ (j : Fin r) (b : Bool),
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
    · have hij' : i = j := Fin.ext hij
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
  rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_bool] at hcard
  unfold fullWeight
  omega

/-- What a search must establish for a closed walk `W`, in the form the lower
bound uses: `W` has at least `sys` edges, and every chain with an even number
of darts at each vertex of color `c` whose restriction is `W` has at least `t`
darts on edges with two darts, where `lim < |W| + t`. -/
def WalkBound [DecidableEq E] (σ : EdgeSection T c E) (lim sys : ℕ) (W : List (E × T.V)) :
    Prop :=
  sys ≤ W.length ∧ ∃ t, lim < W.length + t ∧ ∀ x : T.Q → ZMod 2, T.push c x = 0 →
    (W.map Prod.fst).Nodup → Multigraph.chainOf W = σ.chain x → t ≤ T.fullWeight c x

/-- The count of odd components gives a `WalkBound`. -/
theorem walkBound_of_walkOK [Finite E] [DecidableEq E] {a b : Fin 3} (σ : EdgeSection T c E)
    {lim sys : ℕ} {W : List (E × T.V)} (h : WalkOK (T.restricted a b σ) lim sys W) :
    WalkBound σ lim sys W := by
  obtain ⟨h1, lab, R, hR, hlt, hcl, hodd⟩ := h
  exact ⟨h1, R.length, hlt, fun x hx hnd hW =>
    length_le_fullWeight σ hx hnd hW lab hR hcl hodd⟩

/-- **The lower bound certified by a cycle search.** See the module
docstring for the hypotheses. Every zero-syndrome chain whose restriction to
`c` is not a boundary has weight more than `lim`. -/
theorem lt_chainWeight_of_search [Fintype E] [DecidableEq E] {a b : Fin 3} (hac : a ≠ c)
    (hbc : b ≠ c)
    (hab : a ≠ b)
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
        D.ok ((W.map fun st => encE st.1).reverse) aux = true → WalkBound σ lim sys W)
    (hsys : sys ≤ lim + 1) {g : ℕ}
    (hgirth : ∀ α : E → ZMod 2, (T.restricted a b σ).toMultigraph.bd α = 0 → α ≠ 0 →
      g ≤ (Finset.univ.filter fun e => α e ≠ 0).card)
    (hlim : lim < sys + g)
    (x : T.Q → ZMod 2) (hx : x ∈ T.homologicalCode.cycles) (hnb : x ∉ T.resBoundaries c) :
    lim < T.homologicalCode.chainWeight x := by
  classical
  set S := T.restricted a b σ with hS
  -- an indecomposable restricted cycle through a base dart is seen by the search
  have core : ∀ y : T.Q → ZMod 2, y ∈ T.resCycles c → y ∉ T.resBoundaries c →
      T.resWeight c y ≤ lim →
      (∀ α : E → ZMod 2, S.bd α = 0 → (∀ e, α e ≠ 0 → σ.chain y e ≠ 0) →
        α = 0 ∨ α = σ.chain y) →
      ∀ q0, B q0 → T.res c y q0 ≠ 0 → (∀ q, T.res c y q ≠ 0 → ty q0 ≤ ty q) →
      ∃ W : List (E × T.V), (W.map Prod.fst).Nodup ∧ Multigraph.chainOf W = σ.chain y ∧
        W.length = T.resWeight c y ∧ WalkBound σ lim sys W := by
    intro y hy hynb hyw hind q0 hq0 hres hmin
    have hresnb : ∀ q, T.res c y q ≠ 0 → T.res c y (T.nb c q) ≠ 0 := fun q hq => by
      rwa [σ.res_eq_chain_num, σ.num_nb, ← σ.res_eq_chain_num]
    have hbd : S.bd (σ.chain y) = 0 := (bd_chain_eq_zero_iff σ hac hbc hab y).2 hy
    have he0 : σ.chain y (σ.num q0) ≠ 0 := by rwa [← σ.res_eq_chain_num]
    obtain ⟨p, e', hW, hvn, hen, hch⟩ := S.toMultigraph.exists_closed_walk_of_indecomposable
      hbd hind he0 (restricted_left_ne_right σ hab _ _)
    set e0 := σ.num q0 with he0def
    set W : List (E × T.V) := (e0, S.right e0) :: p ++ [(e', S.left e0)] with hWdef
    have hWe : W.map Prod.fst = (e0 :: p.map Prod.fst) ++ [e'] := by simp [hWdef]
    have hnd : (W.map Prod.fst).Nodup := hWe ▸ hen
    have hlen : W.length = T.resWeight c y := by
      rw [σ.resWeight_eq_card, ← hch, ← List.length_map (f := Prod.fst),
        ← List.toFinset_card_of_nodup hnd]
      congr 1
      ext e
      simp [Multigraph.chainOf_apply_of_nodup hnd]
    have hsig : walkSig sig W ≠ 0 := by
      have hex : ∃ i, sigBit sig i (σ.chain y) ≠ 0 := by
        by_contra hno
        push Not at hno
        obtain ⟨t, ht⟩ := C.exists_faceBd_eq (bd_faceBd σ hac hbc) hsigF hbd hno
        exact hynb ((mem_resBoundaries_iff (a := a) (b := b) σ y).2 ⟨t, ht⟩)
      obtain ⟨i, hi⟩ := hex
      exact walkSig_ne_zero_of_sigBit sig (hch ▸ hi)
    obtain ⟨D, hEnc, hDsig, hdfs, hok⟩ := hsearch q0 hq0 (hmin _ (hresnb q0 hres))
    -- every edge of the walk has both darts of at least the type of `q0`
    have hallow : ∀ st ∈ W, ty q0 ≤ ty (σ.dart st.1) ∧ ty q0 ≤ ty (T.nb c (σ.dart st.1)) := by
      intro st hst
      have hmem : st.1 ∈ W.map Prod.fst := List.mem_map.2 ⟨st, hst, rfl⟩
      have hne : σ.chain y st.1 ≠ 0 := by
        rw [← hch, Multigraph.chainOf_apply_of_nodup hnd, ite_eq_left hmem]
        exact one_ne_zero
      have hd : T.res c y (σ.dart st.1) ≠ 0 := by
        rwa [σ.res_eq_chain_num, σ.num_dart]
      exact ⟨hmin _ hd, hmin _ (hresnb _ hd)⟩
    have hDs : (fun e => D.sig (encE e)) = sig := funext hDsig
    have hvn' := List.nodup_cons.1 hvn
    have hvn'' := List.nodup_cons.1 hvn'.2
    have hW2 : S.toMultigraph.IsWalk (S.right e0) (p ++ [(e', S.left e0)]) := hW.2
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
        σ.chain v ≠ 0 ∧ T.resWeight c u + T.resWeight c v = T.resWeight c y := by
    intro y hynb α hbdy hbdα hsub hα0 hαy
    set β := σ.chain y + α with hβ
    have hβ0 : β ≠ 0 := fun h => hαy (funext fun e =>
      (CharTwo.add_eq_zero.1 (congrFun h e)).symm)
    have hbdβ : S.bd β = 0 := by rw [hβ, map_add, hbdy, hbdα, add_zero]
    have hcα : σ.chain (σ.lift α) = α := σ.chain_lift α
    have hcβ : σ.chain (σ.lift β) = β := σ.chain_lift β
    have hmα : σ.lift α ∈ T.resCycles c :=
      (bd_chain_eq_zero_iff σ hac hbc hab _).1 (by rw [hcα]; exact hbdα)
    have hmβ : σ.lift β ∈ T.resCycles c :=
      (bd_chain_eq_zero_iff σ hac hbc hab _).1 (by rw [hcβ]; exact hbdβ)
    have hw : T.resWeight c (σ.lift α) + T.resWeight c (σ.lift β) = T.resWeight c y := by
      rw [σ.resWeight_eq_card, σ.resWeight_eq_card, σ.resWeight_eq_card, hcα, hcβ,
        ← Finset.card_union_of_disjoint]
      · congr 1
        ext e
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, hβ,
          Pi.add_apply]
        have := hsub e
        generalize σ.chain y e = g at this ⊢
        generalize α e = a' at this ⊢
        revert g a'
        decide
      · rw [Finset.disjoint_filter]
        intro e _ h1 h2
        have := hsub e h1
        simp only [hβ, Pi.add_apply] at h2
        generalize σ.chain y e = g at this h2
        generalize α e = a' at h1 h2
        revert g a'
        decide
    by_cases hαb : σ.lift α ∈ T.resBoundaries c
    · refine ⟨σ.lift β, σ.lift α, hmβ, fun hβb => hynb ?_, hmα, by rw [hcα]; exact hα0,
        by rw [add_comm]; exact hw⟩
      obtain ⟨t1, ht1⟩ := (mem_resBoundaries_iff (a := a) (b := b) σ _).1 hαb
      obtain ⟨t2, ht2⟩ := (mem_resBoundaries_iff (a := a) (b := b) σ _).1 hβb
      refine (mem_resBoundaries_iff (a := a) (b := b) σ y).2 ⟨t1 + t2, ?_⟩
      rw [map_add, ← ht1, ← ht2, hcα, hcβ, hβ]
      funext e
      have h3 : ∀ g a' : ZMod 2, g = a' + (g + a') := by decide
      exact h3 _ _
    · exact ⟨σ.lift α, σ.lift β, hmα, hαb, hmβ, by rw [hcβ]; exact hβ0, hw⟩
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
          obtain ⟨u, v, hu, hunb, -, hv0, huv⟩ :=
            split (y ∘ ψ) hy'nb α hbdy' hbdα hsub hno.1 hno.2
          have hvpos := pos_of_ne v hv0
          have := ih (T.resWeight c u) (by omega) u rfl hu hunb
          omega) q0 hq0 hq0res hq0min
      have := hWok.1
      omega
  -- the main bound
  by_contra hle
  rw [not_lt] at hle
  obtain ⟨ψ, hψ, q0, hq0, hq0res, hq0min⟩ := exists_isAut_res_min ty hB (res_ne x hnb)
  have hx' : x ∘ ψ ∈ T.homologicalCode.cycles := hψ.comp_mem_cycles hx
  have hx'r : x ∘ ψ ∈ T.resCycles c := T.cycles_le_resCycles c hx'
  have hx'nb : x ∘ ψ ∉ T.resBoundaries c := fun h => hnb (hψ.comp_mem_resBoundaries_iff.1 h)
  have hw' : T.homologicalCode.chainWeight (x ∘ ψ) = T.homologicalCode.chainWeight x :=
    IsAut.chainWeight_comp ψ x
  have hrw : T.resWeight c (x ∘ ψ) ≤ T.homologicalCode.chainWeight (x ∘ ψ) :=
    T.resWeight_le_chainWeight c (x ∘ ψ)
  have hbdx' := (bd_chain_eq_zero_iff σ hac hbc hab (x ∘ ψ)).2 hx'r
  obtain ⟨W, hnd, hch, hlen, hWok⟩ := core (x ∘ ψ) hx'r hx'nb (by omega)
    (fun α hbdα hsub => by
      by_contra hno
      rw [not_or] at hno
      obtain ⟨u, v, hu, hunb, hv, hv0, huv⟩ :=
        split (x ∘ ψ) hx'nb α hbdx' hbdα hsub hno.1 hno.2
      have h1 := sysL _ u rfl hu hunb
      have h3 : g ≤ T.resWeight c v := by
        rw [σ.resWeight_eq_card]
        exact hgirth _ ((bd_chain_eq_zero_iff σ hac hbc hab v).2 hv) hv0
      omega) q0 hq0 hq0res hq0min
  obtain ⟨-, t, hlt, hfull⟩ := hWok
  have hfull' := hfull (x ∘ ψ) ((mem_cycles_iff c).1 hx').2 hnd hch
  have := T.chainWeight_eq_resWeight_add_fullWeight c (x ∘ ψ)
  omega

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
