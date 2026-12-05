module

public import QEC.Stabilizer.Framework.ColorSurface.Restriction

/-!
# Walking around a vertex

The triangles around a vertex of color `c` form a cycle: starting from one of
them and crossing sides of the other two colors `a`, `b` alternately visits
all of them. `rotList a b k r` lists the first `k` triangles of this walk from
`r`, and `rotEnd a b k r` is the triangle reached after `k` steps.

If the walk closes up after an even number `k > 0` of steps, the list is
exactly the star of the vertex (`mem_rotList_iff`), and when it has no
repetition a sum over the star is a sum over the list (`sum_star_eq_sum_rotList`).
This turns a condition on every star into a local, linear-time check.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators

namespace ColorTriangulation

variable (T : ColorTriangulation)

/-- The `i`-th triangle of the walk around a vertex from `r`, crossing a side
of color `a` first, then `b`, alternately. -/
def rotSeq (a b : Fin 3) (r : T.Q) : ℕ → T.Q
  | 0 => r
  | i + 1 => T.nb (if i % 2 = 0 then a else b) (rotSeq a b r i)

/-- The first `k` triangles of the walk around a vertex from `r`. -/
def rotList (a b : Fin 3) : ℕ → T.Q → List T.Q
  | 0, _ => []
  | k + 1, r => r :: rotList b a k (T.nb a r)

/-- The triangle reached after `k` steps of the walk from `r`. -/
def rotEnd (a b : Fin 3) : ℕ → T.Q → T.Q
  | 0, r => r
  | k + 1, r => rotEnd b a k (T.nb a r)

variable {T}

theorem rotSeq_succ' (a b : Fin 3) (r : T.Q) (i : ℕ) :
    T.rotSeq a b r (i + 1) = T.rotSeq b a (T.nb a r) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : (if (i + 1) % 2 = 0 then a else b) = if i % 2 = 0 then b else a := by
      rcases Nat.mod_two_eq_zero_or_one i with h | h <;> simp [h, Nat.add_mod]
    change T.nb (if (i + 1) % 2 = 0 then a else b) (T.rotSeq a b r (i + 1)) =
      T.nb (if i % 2 = 0 then b else a) (T.rotSeq b a (T.nb a r) i)
    rw [ih, h]

theorem rotEnd_eq_rotSeq (a b : Fin 3) (k : ℕ) (r : T.Q) :
    T.rotEnd a b k r = T.rotSeq a b r k := by
  induction k generalizing a b r with
  | zero => rfl
  | succ k ih => rw [rotEnd, ih, rotSeq_succ']

theorem rotList_eq_map (a b : Fin 3) (k : ℕ) (r : T.Q) :
    T.rotList a b k r = (List.range k).map (T.rotSeq a b r) := by
  induction k generalizing a b r with
  | zero => rfl
  | succ k ih =>
    rw [rotList, ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    refine congrArg (List.cons r) (List.map_congr_left fun i _ => ?_)
    exact (rotSeq_succ' a b r i).symm

/-- The walk stays around the same vertex. -/
theorem vtx_rotSeq {a b c : Fin 3} (hac : a ≠ c) (hbc : b ≠ c) (r : T.Q) (i : ℕ) :
    T.vtx c (T.rotSeq a b r i) = T.vtx c r := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [rotSeq]
    split_ifs
    · rw [T.vtx_nb c a hac.symm, ih]
    · rw [T.vtx_nb c b hbc.symm, ih]

/-- **The star of a vertex as a walk.** If the walk around the vertex of color
`c` of `r` closes up after an even number `k > 0` of steps, its first `k`
triangles are exactly the triangles around that vertex. -/
theorem mem_rotList_iff {a b c : Fin 3} (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b) {k : ℕ}
    {r : T.Q} (hk : 0 < k) (heven : k % 2 = 0) (hclose : T.rotEnd a b k r = r) (q : T.Q) :
    q ∈ T.rotList a b k r ↔ T.vtx c q = T.vtx c r := by
  rw [rotEnd_eq_rotSeq] at hclose
  rw [rotList_eq_map, List.mem_map]
  refine ⟨?_, fun hq => ?_⟩
  · rintro ⟨i, -, rfl⟩
    exact vtx_rotSeq hac hbc r i
  · have hmem : ∀ i, i < k → ∃ j ∈ List.range k, T.rotSeq a b r j = T.rotSeq a b r i :=
      fun i hi => ⟨i, List.mem_range.2 hi, rfl⟩
    -- the list is closed under crossing the sides of colors `a` and `b`
    have hclosed : ∀ i, i < k → ∀ a' : Fin 3, a' ≠ c →
        ∃ j ∈ List.range k, T.rotSeq a b r j = T.nb a' (T.rotSeq a b r i) := by
      intro i hi a' ha'
      rcases Nat.mod_two_eq_zero_or_one i with hpar | hpar
      · -- `i` even: the next step crosses `a`, the previous one crossed `b`
        obtain rfl | rfl := eq_or_eq_of_ne hac hbc hab ha'
        · refine ⟨i + 1, List.mem_range.2 (by omega), ?_⟩
          rw [rotSeq, ite_eq_left hpar]
        · rcases Nat.eq_zero_or_pos i with rfl | hpos
          · refine ⟨k - 1, List.mem_range.2 (by omega), ?_⟩
            have hk1 : T.rotSeq a a' r k = T.nb a' (T.rotSeq a a' r (k - 1)) := by
              obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
              rw [rotSeq, ite_eq_right (by omega)]
              rfl
            change T.rotSeq a a' r (k - 1) = T.nb a' r
            exact ((congrArg (T.nb a') (hclose.symm.trans hk1)).trans (T.nb_nb a' _)).symm
          · refine ⟨i - 1, List.mem_range.2 (by omega), ?_⟩
            obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hpos.ne'
            rw [rotSeq, ite_eq_right (by omega), T.nb_nb]
            rfl
      · -- `i` odd: the next step crosses `b`, the previous one crossed `a`
        obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
        obtain rfl | rfl := eq_or_eq_of_ne hac hbc hab ha'
        · refine ⟨m, List.mem_range.2 (by omega), ?_⟩
          rw [rotSeq, ite_eq_left (by omega), T.nb_nb]
        · by_cases hlast : m + 2 < k
          · refine ⟨m + 2, List.mem_range.2 hlast, ?_⟩
            rw [rotSeq, ite_eq_right (by omega)]
          · have hk2 : k = m + 2 := by omega
            refine ⟨0, List.mem_range.2 hk, ?_⟩
            subst hk2
            have h2 : T.rotSeq a a' r (m + 2) = T.nb a' (T.rotSeq a a' r (m + 1)) := by
              rw [rotSeq, ite_eq_right (by omega)]
            exact hclose.symm.trans h2
    have hpath := T.link_connected c r q hq.symm
    clear hq
    induction hpath with
    | refl => exact ⟨0, List.mem_range.2 hk, rfl⟩
    | tail _ hstep ih =>
      obtain ⟨i, hi, hi'⟩ := ih
      obtain ⟨a', ha', rfl⟩ := hstep
      rw [← hi']
      exact hclosed i (List.mem_range.1 hi) a' ha'

/-- A sum over the star of a vertex is a sum along the walk around it. -/
theorem sum_star_eq_sum_rotList {a b c : Fin 3} (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b)
    {k : ℕ} {r : T.Q} (hk : 0 < k) (heven : k % 2 = 0) (hclose : T.rotEnd a b k r = r)
    (hnd : (T.rotList a b k r).Nodup) {M : Type*} [AddCommMonoid M] (y : T.Q → M) :
    ∑ q, (if T.vtx c q = T.vtx c r then y q else 0) = ((T.rotList a b k r).map y).sum := by
  rw [← List.sum_toFinset y hnd, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext q
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, List.mem_toFinset,
    mem_rotList_iff hac hbc hab hk heven hclose]

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
