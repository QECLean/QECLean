module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Walks

/-!
# A certified search for short closed walks with nonzero signature

Let `G` be a multigraph whose edges carry a signature `sig e : ℕ`, read as a
bit vector and added by XOR. `SearchData.dfs` enumerates the closed walks
through a start vertex `s` that visit no vertex twice, have at most a given
number of steps, and have nonzero total signature, and checks a predicate `ok`
on the edges of each. It also threads an auxiliary state along the walk, which
`ok` may use as an untrusted hint. It works on natural-number codes of the vertices and
edges only, so it can be evaluated by the kernel.

A partial walk is abandoned when it cannot be closed in time. This uses two
potentials on the vertices, relative to labels `pre v`:

* `d0 v` is a lower bound for the length of any walk from `v` to `s`;
* `d1 v` is a lower bound for the length of a walk from `v` to `s` whose
  signature differs from `pre v`.

Both are certified by a local condition on every edge (`Encodes.d0_step`,
`Encodes.d1_step`), from which the bounds follow by induction on the walk
(`Encodes.le_length`). The labels and potentials are untrusted input.

`Encodes.dfs_sound` is the soundness statement: if the search returns `true`,
`ok` holds for every such closed walk.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

/-- The XOR of the signatures of the edges of a walk. -/
def walkSig {V E : Type} (sig : E → ℕ) : List (E × V) → ℕ
  | [] => 0
  | st :: p => sig st.1 ^^^ walkSig sig p

theorem walkSig_append {V E : Type} (sig : E → ℕ) (p p' : List (E × V)) :
    walkSig sig (p ++ p') = walkSig sig p ^^^ walkSig sig p' := by
  induction p with
  | nil => simp [walkSig]
  | cons st p ih => simp only [List.cons_append, walkSig, ih, Nat.xor_assoc]

/-- The data of a search from one start vertex, on natural-number codes. -/
structure SearchData where
  /-- The steps available at a vertex: pairs (edge, other end). -/
  adj : ℕ → List (ℕ × ℕ)
  /-- The signature of an edge. -/
  sig : ℕ → ℕ
  /-- The start vertex. -/
  s : ℕ
  /-- A lower bound for the distance to the start vertex. -/
  d0 : ℕ → ℕ
  /-- A lower bound for the length of a walk to the start vertex whose
  signature is not `pre`. -/
  d1 : ℕ → ℕ
  /-- The reference signature of a vertex. -/
  pre : ℕ → ℕ
  /-- An auxiliary state carried along the walk, updated at every edge. It is
  a hint for `ok` and has no meaning for the soundness of the search. -/
  step : List ℕ → ℕ → List ℕ
  /-- The predicate checked on every closed walk found, given as the list of
  its edges in reverse order, together with the auxiliary state. -/
  ok : List ℕ → List ℕ → Bool

namespace SearchData

variable (D : SearchData)

/-- The least number of further steps after which a walk with signature `σ`
so far, now at `u`, can close up with nonzero total signature. -/
def need (u σ : ℕ) : ℕ := if σ = D.pre u then D.d1 u else D.d0 u

/-- The search. `dfs b v σ vis acc aux`: at most `b` further steps are allowed,
the walk is at `v`, its signature so far is `σ`, `vis` is the bit mask of the
vertices visited after the start vertex, `acc` lists its edges in reverse
order, and `aux` is the auxiliary state. -/
def dfs : ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | 0, _, _, _, _, _ => true
  | b + 1, v, σ, vis, acc, aux => (D.adj v).all fun st =>
      if st.2 = D.s then
        (σ ^^^ D.sig st.1 == 0) || D.ok (st.1 :: acc) (D.step aux st.1)
      else if vis.testBit st.2 then true
      else if b < D.need st.2 (σ ^^^ D.sig st.1) then true
      else dfs b st.2 (σ ^^^ D.sig st.1) (vis ||| 1 <<< st.2) (st.1 :: acc) (D.step aux st.1)

/-- The search below a path of branch choices. `dfsSub π b v σ vis acc aux`
follows only the `i`-th listed step at the current vertex, for the successive
`i` of `π`, and then searches as `dfs`. A search succeeds if it succeeds below
each of its branches (`dfsSub_of_children`), which cuts a long search into
independent checks. -/
def dfsSub : List ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List ℕ → Bool
  | [], b, v, σ, vis, acc, aux => D.dfs b v σ vis acc aux
  | _ :: _, 0, _, _, _, _, _ => true
  | i :: π, b + 1, v, σ, vis, acc, aux =>
    match (D.adj v)[i]? with
    | none => true
    | some st =>
      if st.2 = D.s then
        (σ ^^^ D.sig st.1 == 0) || D.ok (st.1 :: acc) (D.step aux st.1)
      else if vis.testBit st.2 then true
      else if b < D.need st.2 (σ ^^^ D.sig st.1) then true
      else dfsSub π b st.2 (σ ^^^ D.sig st.1) (vis ||| 1 <<< st.2) (st.1 :: acc)
        (D.step aux st.1)

/-- A search below a path succeeds if it succeeds below each of its branches,
where `dmax` bounds the number of steps listed at a vertex. -/
theorem dfsSub_of_children {dmax : ℕ} (hlen : ∀ v, (D.adj v).length ≤ dmax) :
    ∀ (π : List ℕ) (b v σ vis : ℕ) (acc aux : List ℕ),
      (∀ i < dmax, D.dfsSub (π ++ [i]) b v σ vis acc aux = true) →
      D.dfsSub π b v σ vis acc aux = true := by
  intro π
  induction π with
  | nil =>
    intro b v σ vis acc aux h
    cases b with
    | zero => rfl
    | succ b =>
      rw [dfsSub, dfs, List.all_eq_true]
      intro st hst
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hst
      have := h i (lt_of_lt_of_le hi (hlen v))
      rw [List.nil_append, dfsSub, List.getElem?_eq_getElem hi] at this
      simpa only [dfsSub] using this
  | cons j π ih =>
    intro b v σ vis acc aux h
    cases b with
    | zero => rfl
    | succ b =>
      rw [dfsSub]
      cases hj : (D.adj v)[j]? with
      | none => rfl
      | some st =>
        have hpos : 0 < dmax := by
          have := (List.getElem?_eq_some_iff.1 hj).1
          have := hlen v
          omega
        have hall : ∀ i < dmax,
            (if st.2 = D.s then
              (σ ^^^ D.sig st.1 == 0) || D.ok (st.1 :: acc) (D.step aux st.1)
            else if vis.testBit st.2 then true
            else if b < D.need st.2 (σ ^^^ D.sig st.1) then true
            else D.dfsSub (π ++ [i]) b st.2 (σ ^^^ D.sig st.1) (vis ||| 1 <<< st.2)
              (st.1 :: acc) (D.step aux st.1)) = true := by
          intro i hi
          have := h i hi
          rwa [List.cons_append, dfsSub, hj] at this
        change (if st.2 = D.s then
            (σ ^^^ D.sig st.1 == 0) || D.ok (st.1 :: acc) (D.step aux st.1)
          else if vis.testBit st.2 then true
          else if b < D.need st.2 (σ ^^^ D.sig st.1) then true
          else D.dfsSub π b st.2 (σ ^^^ D.sig st.1) (vis ||| 1 <<< st.2)
            (st.1 :: acc) (D.step aux st.1)) = true
        by_cases h1 : st.2 = D.s
        · have := hall 0 hpos
          rw [ite_eq_left h1] at this ⊢
          exact this
        · by_cases h2 : vis.testBit st.2 = true
          · rw [ite_eq_right h1, ite_eq_left h2]
          · by_cases h3 : b < D.need st.2 (σ ^^^ D.sig st.1)
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_left h3]
            · rw [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3]
              refine ih _ _ _ _ _ _ fun i hi => ?_
              have := hall i hi
              rwa [ite_eq_right h1, ite_eq_right h2, ite_eq_right h3] at this

end SearchData

/-- The search data `D` describes the multigraph `G` and the start vertex `s`
through the codes `encV`, `encE`, and its potentials are valid. -/
structure Encodes {V E : Type} (G : Multigraph V E) (D : SearchData) (encV : V → ℕ)
    (encE : E → ℕ) (s : V) (ok : E → Prop) : Prop where
  /-- Distinct vertices have distinct codes. -/
  encV_injective : Function.Injective encV
  /-- The start vertex of the data is the code of `s`. -/
  s_eq : D.s = encV s
  /-- Every step of the graph is listed. -/
  adj_complete : ∀ e a v, ok e → G.Joins e a v → (encE e, encV v) ∈ D.adj (encV a)
  /-- The reference signature of the start vertex is zero. -/
  pre_s : D.pre (encV s) = 0
  /-- The start vertex is at distance zero. -/
  d0_s : D.d0 (encV s) = 0
  /-- `d0` decreases by at most one along an edge. -/
  d0_step : ∀ e a v, ok e → G.Joins e a v → D.d0 (encV a) ≤ D.d0 (encV v) + 1
  /-- `d1` decreases by at most one along an edge compatible with the reference
  signatures, and is at most `d0 + 1` across any other edge. -/
  d1_step : ∀ e a v, ok e → G.Joins e a v → D.d1 (encV a) ≤
    (if D.pre (encV a) ^^^ D.sig (encE e) = D.pre (encV v) then D.d1 (encV v)
      else D.d0 (encV v)) + 1

namespace Encodes

variable {V E : Type} {G : Multigraph V E} {D : SearchData} {encV : V → ℕ} {encE : E → ℕ}
  {s : V} {ok : E → Prop}

/-- The potentials bound the length of a walk to the start vertex through
edges of the search. -/
theorem le_length (h : Encodes G D encV encE s ok) {v : V} {p : List (E × V)}
    (hp : G.IsWalk v p) (hokp : ∀ st ∈ p, ok st.1) (hend : walkEnd v p = s) :
    D.d0 (encV v) ≤ p.length ∧
      (walkSig (fun e => D.sig (encE e)) p ≠ D.pre (encV v) → D.d1 (encV v) ≤ p.length) := by
  induction p generalizing v with
  | nil =>
    have hv : v = s := hend
    subst hv
    exact ⟨by rw [h.d0_s]; exact Nat.zero_le _, fun hne => absurd h.pre_s.symm hne⟩
  | cons st p ih =>
    obtain ⟨hj, hp'⟩ := hp
    have hst := hokp st List.mem_cons_self
    obtain ⟨ih0, ih1⟩ := ih hp' (fun st' hst' => hokp st' (List.mem_cons_of_mem _ hst')) hend
    refine ⟨(h.d0_step _ _ _ hst hj).trans (Nat.succ_le_succ ih0), fun hne => ?_⟩
    refine (h.d1_step _ _ _ hst hj).trans (Nat.succ_le_succ ?_)
    split_ifs with hc
    · refine ih1 fun heq => hne ?_
      change D.sig (encE st.1) ^^^ walkSig (fun e => D.sig (encE e)) p = D.pre (encV v)
      rw [heq, ← hc, Nat.xor_comm (D.pre (encV v)), Nat.xor_xor_cancel_left]
    · exact ih0

/-- **Soundness of the search.** If the search from the state reached after a
partial walk returns `true`, then `ok` holds for every completion of that walk
through edges of the search
to a closed walk at `s` which stays within the budget, avoids the visited
vertices, repeats no vertex and has nonzero total signature. -/
theorem dfs_sound (h : Encodes G D encV encE s ok) :
    ∀ (b : ℕ) (v : V) (σ vis : ℕ) (acc aux : List ℕ) (p : List (E × V)) (e' : E),
      D.dfs b (encV v) σ vis acc aux = true →
      G.IsWalk v (p ++ [(e', s)]) →
      (∀ st ∈ p ++ [(e', s)], ok st.1) →
      (p.map Prod.snd).Nodup →
      (∀ u ∈ p.map Prod.snd, u ≠ s ∧ vis.testBit (encV u) = false) →
      p.length + 1 ≤ b →
      σ ^^^ walkSig (fun e => D.sig (encE e)) (p ++ [(e', s)]) ≠ 0 →
      ∃ aux', D.ok (((p ++ [(e', s)]).map fun st => encE st.1).reverse ++ acc) aux' = true := by
  intro b
  induction b with
  | zero => intro v σ vis acc aux p e' _ _ _ _ _ hlen; omega
  | succ b ih =>
    intro v σ vis acc aux p e' hdfs hW hokp hnd hvis hlen hsig
    rw [SearchData.dfs, List.all_eq_true] at hdfs
    rcases p with _ | ⟨st, p⟩
    · -- the walk closes up now
      have hj : G.Joins e' v s := hW.1
      have := hdfs _ (h.adj_complete _ _ _ (hokp _ List.mem_cons_self) hj)
      rw [ite_eq_left h.s_eq.symm, Bool.or_eq_true, beq_iff_eq] at this
      rcases this with h0 | hok
      · exact absurd (by simpa [walkSig] using h0) hsig
      · exact ⟨_, by simpa using hok⟩
    · -- one more step, to `st.2`
      obtain ⟨hj, hW'⟩ := hW
      have hu := hvis st.2 (by simp)
      have hstep := hdfs _ (h.adj_complete _ _ _ (hokp st List.mem_cons_self) hj)
      have hne : encV st.2 ≠ D.s := fun heq => hu.1 (h.encV_injective (heq.trans h.s_eq))
      rw [ite_eq_right hne, hu.2] at hstep
      simp only [Bool.false_eq_true, ite_false] at hstep
      have hlen' : p.length + 1 ≤ b := by
        simp only [List.length_cons] at hlen
        omega
      have hsig' : (σ ^^^ D.sig (encE st.1)) ^^^
          walkSig (fun e => D.sig (encE e)) (p ++ [(e', s)]) ≠ 0 := by
        rwa [List.cons_append, walkSig, ← Nat.xor_assoc] at hsig
      split_ifs at hstep with hprune
      · -- the walk cannot close up in time
        exfalso
        have hend : walkEnd st.2 (p ++ [(e', s)]) = s := by
          rw [Multigraph.walkEnd_append]
          rfl
        have hW'' : G.IsWalk st.2 (p ++ [(e', s)]) := hW'
        obtain ⟨hd0, hd1⟩ := h.le_length hW''
          (fun st' hst' => hokp st' (List.mem_cons_of_mem _ hst')) hend
        rw [List.length_append, List.length_singleton] at hd0 hd1
        unfold SearchData.need at hprune
        split_ifs at hprune with hc
        · have := hd1 fun heq => hsig' (by rw [heq, ← hc, Nat.xor_self])
          omega
        · omega
      · obtain ⟨aux', this⟩ := ih st.2 _ _ _ _ p e' hstep hW'
          (fun st' hst' => hokp st' (List.mem_cons_of_mem _ hst')) (List.nodup_cons.1 hnd).2
          (fun u hu' => ⟨(hvis u (List.mem_cons_of_mem _ hu')).1, by
            rw [Nat.testBit_or, (hvis u (List.mem_cons_of_mem _ hu')).2, Bool.false_or,
              Nat.one_shiftLeft, Nat.testBit_two_pow]
            exact decide_eq_false fun heq => (List.nodup_cons.1 hnd).1
              (h.encV_injective heq ▸ hu')⟩)
          hlen' hsig'
        exact ⟨aux', by simpa using this⟩

end Encodes

end Quantum.Stabilizer.ColorSurface
