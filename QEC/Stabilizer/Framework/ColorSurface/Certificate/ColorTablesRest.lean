module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorTables
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.TwoCycles

/-!
# The per-color certificate when the restriction may have two cycles

The checks of `ColorTables` for the regime `lim < sys + 12` of
`lt_chainWeight_of_search_rest`, on the same tables. `ColorTables.ValidRest`
replaces `ColorTables.Valid`:

* no vertex lies on a cycle of length four (`SquareOK`), so that every cycle
  of the restricted lattice, which is bipartite, has at least six edges;
* the first search settles a closed walk by its odd components (`okWalk`) or
  by nested cuts that need not all be odd (`okCutSkip`): a seed component,
  then a few times the previous set with its neighbors, of which enough are
  closed under the walk and contain an odd number of its edges. Both bounds
  hold whatever short cycle the restriction contains besides the walk;
* the second search (`shortCheck`) lists the closed walks of at most
  `lim - sys` edges through the base edge and checks each with `okShort`: an
  even number `b` of edges, and every vertex of color `c` at its edges within
  `b / 4` steps of one of them (`ballL`).
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

namespace ColorTables

variable (D : Tables) (K : ColorTables)

/-- The bit mask of a list of vertices with the bits of `m`. Every step tests
the mask built so far, so that the kernel evaluates it step by step; the fold
of `maskOf` is evaluated only at its end, nested as deep as the list is
long. -/
def maskGo : List ℕ → ℕ → ℕ
  | [], m => m
  | f :: l, m => bif Nat.testBit m (f + 1) then maskGo l m
    else maskGo l (Nat.lor m (Nat.shiftLeft 1 (f + 1)))

/-- The bit mask of a list of vertices: bit `f + 1` for the vertex `f`. -/
def maskS (l : List ℕ) : ℕ := maskGo l 0

theorem testBit_maskGo {k : ℕ} : ∀ {l : List ℕ} {m : ℕ},
    (maskGo l m).testBit (k + 1) = true ↔ k ∈ l ∨ m.testBit (k + 1) = true
  | [], m => by simp [maskGo]
  | f :: l, m => by
    rw [maskGo]
    cases h : Nat.testBit m (f + 1) with
    | true =>
      rw [Bool.cond_true, testBit_maskGo, List.mem_cons]
      refine ⟨fun h1 => h1.imp_left Or.inr, ?_⟩
      rintro ((rfl | h1) | h1)
      exacts [Or.inr h, Or.inl h1, Or.inr h1]
    | false =>
      rw [Bool.cond_false, testBit_maskGo, List.mem_cons]
      change _ ∨ (m ||| 1 <<< (f + 1)).testBit (k + 1) = true ↔ _
      rw [Nat.testBit_or, Bool.or_eq_true, Nat.one_shiftLeft, Nat.testBit_two_pow,
        decide_eq_true_eq]
      constructor
      · rintro (h1 | h1 | h1)
        · exact Or.inl (Or.inr h1)
        · exact Or.inr h1
        · exact Or.inl (Or.inl (by omega))
      · rintro ((h1 | h1) | h1)
        · exact Or.inr (Or.inr (by omega))
        · exact Or.inl h1
        · exact Or.inr (Or.inl h1)

theorem testBit_maskS {k : ℕ} {l : List ℕ} : (maskS l).testBit (k + 1) = true ↔ k ∈ l := by
  rw [maskS, testBit_maskGo]
  simp

/-- The neighbors, in the shrunk lattice, of a vertex of color `c`: the
vertices across the edges of the triangles around it. -/
def nbrs (f : ℕ) : List ℕ :=
  (D.rotListN K.a K.b (K.deg f) (D.lrep f)).map fun q => D.vtx K.c (D.nb K.c q)

/-- The loop of `growS`: the vertices `g` of the first list are added to the
set with mask `m` and list `out`, a vertex on the walk with its whole
component. -/
def growGo (comps acc : List ℕ) : List ℕ → ℕ → List ℕ → List ℕ
  | [], _, out => out
  | g :: gs, m, out =>
    bif Nat.testBit m (g + 1) then growGo comps acc gs m out
    else match comps.find? fun cmp => Nat.testBit cmp (g + 1) with
      | some cmp => growGo comps acc gs (Nat.lor m cmp) (K.facesOf D cmp acc ++ out)
      | none => growGo comps acc gs (Nat.lor m (Nat.shiftLeft 1 (g + 1))) (g :: out)

/-- A candidate for the next cut, as `grow`: the vertices of `l` with all
their neighbors, a neighbor on the walk coming with its whole component. An
untrusted computation, evaluated step by step; `cutsSkip` checks what it
uses. -/
def growS (comps l acc : List ℕ) : List ℕ :=
  K.growGo D comps acc (l.flatMap (K.nbrs D)) (maskS l) l

/-- `k` closed odd cuts among the next `r` sets above the list `l` of
vertices, each set containing the previous one with all its neighbors. -/
def cutsSkip (comps acc : List ℕ) : ℕ → ℕ → List ℕ → Bool
  | _, 0, _ => true
  | 0, _ + 1, _ => false
  | r + 1, k + 1, l =>
    (l.all fun f => Nat.testBit (maskS (K.growS D comps l acc)) (f + 1)) &&
      K.nbrOK D l (maskS (K.growS D comps l acc)) &&
      cutsSkip comps acc r
        (bif K.cutOK D (maskS (K.growS D comps l acc)) acc then k else k + 1)
        (K.growS D comps l acc)

/-- The check of a closed walk by nested cuts: an odd component of the walk,
then `(lim - length) / 2 + 1` times the previous set with its neighbors, such
that all these sets but at most one are closed under the edges of the walk
and contain an odd number of them. Each of those is left by an edge with two
darts, and the other set only has to be nested. -/
def okCutSkip (acc comps : List ℕ) : Bool :=
  Nat.ble K.sys acc.length &&
    comps.any fun cmp => Nat.testBit cmp 0 &&
      K.cutsSkip D comps acc ((K.lim - acc.length) / 2 + 1)
        (bif K.cutOK D (maskS (K.facesOf D cmp acc)) acc then (K.lim - acc.length) / 2
          else (K.lim - acc.length) / 2 + 1)
        (K.facesOf D cmp acc)

/-- The sets that a successful `cutsSkip` has checked, as lists of vertices,
and the levels at which they are closed odd cuts. -/
theorem exists_cuts_of_cutsSkip {comps acc : List ℕ} : ∀ (r k : ℕ) (l : List ℕ),
    K.cutsSkip D comps acc r k l = true →
    ∃ (L : ℕ → List ℕ) (m : ℕ) (J : List ℕ), L 0 = l ∧
      (∀ j < m, (∀ f ∈ L j, f ∈ L (j + 1)) ∧
        K.nbrOK D (L j) (maskS (L (j + 1))) = true) ∧
      J.Nodup ∧ (∀ j ∈ J, 1 ≤ j ∧ j ≤ m ∧ K.cutOK D (maskS (L j)) acc = true) ∧
      k ≤ J.length
  | _, 0, l, _ => ⟨fun _ => l, 0, [], rfl, fun j hj => absurd hj (Nat.not_lt_zero j),
      List.nodup_nil, fun j hj => absurd hj List.not_mem_nil, Nat.zero_le _⟩
  | 0, k + 1, l, h => by
    rw [cutsSkip] at h
    exact absurd h (by decide)
  | r + 1, k + 1, l, h => by
    rw [cutsSkip, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨h2, h3⟩, h4⟩ := h
    have key : ∃ k', K.cutsSkip D comps acc r k' (K.growS D comps l acc) = true ∧
        ((K.cutOK D (maskS (K.growS D comps l acc)) acc = true ∧ k ≤ k') ∨ k + 1 ≤ k') := by
      cases hc : K.cutOK D (maskS (K.growS D comps l acc)) acc with
      | true =>
        rw [hc, Bool.cond_true] at h4
        exact ⟨k, h4, Or.inl ⟨rfl, Nat.le_refl k⟩⟩
      | false =>
        rw [hc, Bool.cond_false] at h4
        exact ⟨k + 1, h4, Or.inr (Nat.le_refl _)⟩
    obtain ⟨k', hk', hkk⟩ := key
    obtain ⟨L, m, J, hL0, hL, hJnd, hJ, hk⟩ := exists_cuts_of_cutsSkip r k' _ hk'
    have hJmap : (J.map (· + 1)).Nodup := hJnd.map (add_left_injective 1)
    refine ⟨fun j => j.casesOn l L, m + 1,
      (if K.cutOK D (maskS (K.growS D comps l acc)) acc = true then [1] else []) ++
        J.map (· + 1), rfl, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero =>
        change (∀ f ∈ l, f ∈ L 0) ∧ K.nbrOK D l (maskS (L 0)) = true
        rw [hL0]
        exact ⟨fun f hf => testBit_maskS.1 (List.all_eq_true.1 h2 f hf), h3⟩
      | succ j => exact hL j (Nat.lt_of_succ_lt_succ hj)
    · by_cases hc : K.cutOK D (maskS (K.growS D comps l acc)) acc = true
      · rw [ite_eq_left hc, List.singleton_append, List.nodup_cons]
        refine ⟨fun h1 => ?_, hJmap⟩
        obtain ⟨j, hj, hj1⟩ := List.mem_map.1 h1
        have := (hJ j hj).1
        omega
      · rw [ite_eq_right hc, List.nil_append]
        exact hJmap
    · intro j hj
      rcases List.mem_append.1 hj with hj | hj
      · by_cases hc : K.cutOK D (maskS (K.growS D comps l acc)) acc = true
        · rw [ite_eq_left hc, List.mem_singleton] at hj
          subst hj
          refine ⟨Nat.le_refl 1, Nat.succ_le_succ (Nat.zero_le m), ?_⟩
          change K.cutOK D (maskS (L 0)) acc = true
          rw [hL0]
          exact hc
        · rw [ite_eq_right hc] at hj
          exact absurd hj List.not_mem_nil
      · obtain ⟨j', hj', rfl⟩ := List.mem_map.1 hj
        obtain ⟨h5, h6, h7⟩ := hJ j' hj'
        exact ⟨Nat.succ_le_succ (Nat.zero_le j'), Nat.succ_le_succ h6, h7⟩
    · rw [List.length_append, List.length_map]
      rcases hkk with ⟨hc, hkk⟩ | hkk
      · rw [ite_eq_left hc, List.length_singleton]
        omega
      · omega

/-- The vertices at most `n` steps from `u` in the shrunk lattice, with
repetitions. -/
def ballL : ℕ → ℕ → List ℕ
  | 0, u => [u]
  | n + 1, u => ballL n u ++ (ballL n u).flatMap (K.nbrs D)

/-- The two sides of every edge of `acc` lie in the set `M`. -/
def sidesIn (M : ℕ) (acc : List ℕ) : Bool :=
  acc.all fun e => Nat.testBit M (K.faceL D e + 1) && Nat.testBit M (K.faceR D e + 1)

/-- The check of a short closed walk with edges `acc`: an even number of
edges, and all the vertices of color `c` at its edges within a quarter of
that number of steps of one of them. -/
def okShort (acc : List ℕ) : Bool :=
  Nat.beq (acc.length % 2) 0 &&
    acc.any fun e0 =>
      K.sidesIn D (maskS (K.ballL D (acc.length / 4) (K.faceL D e0))) acc ||
        K.sidesIn D (maskS (K.ballL D (acc.length / 4) (K.faceR D e0))) acc

/-- The data of the first search of the base dart `q0`: as `searchData`, with
the nested cuts of `okCutSkip`. -/
def searchDataRest (q0 : ℕ) : SearchData where
  adj := fun v => (K.adj D v).filter fun st => Nat.ble (q0 % K.per) (K.etab D st.1)
  sig := K.sig
  s := K.left D (K.num D q0)
  d0 := K.d0 (K.sclass q0)
  d1 := K.d1 (K.sclass q0)
  pre := K.pre (K.sclass q0)
  step := fun aux e => addComp aux (K.faceL D e) (K.faceR D e)
  ok := fun acc aux => okWalk K.lim K.sys (K.faceL D) (K.faceR D) acc aux ||
    K.okCutSkip D acc aux

/-- The first search from the base dart `q0` below a path of branch choices
(see `SearchData.dfsSub`). -/
def searchSubRest (q0 : ℕ) (π : List ℕ) : Bool :=
  (K.searchDataRest D q0).dfsSub π (K.lim - 1) (K.right D (K.num D q0))
    (K.sig (K.num D q0)) (1 <<< K.right D (K.num D q0)) [K.num D q0]
    (addComp [] (K.faceL D (K.num D q0)) (K.faceR D (K.num D q0)))

/-- A search below a path succeeds if it succeeds below each of its branches. -/
theorem searchSubRest_of_children {q0 : ℕ} {π : List ℕ}
    (h : ∀ i < K.dmax, K.searchSubRest D q0 (π ++ [i]) = true) :
    K.searchSubRest D q0 π = true :=
  (K.searchDataRest D q0).dfsSub_of_children
    (fun v => (List.length_filter_le _ _).trans (K.length_adj_le D v)) π _ _ _ _ _ _ h

/-- The first searches below several branches of a path at once. -/
def searchSubsRest (q0 : ℕ) (π is : List ℕ) : Bool :=
  is.all fun i => K.searchSubRest D q0 (π ++ [i])

theorem searchSubRest_of_searchSubsRest {q0 : ℕ} {π is : List ℕ}
    (h : K.searchSubsRest D q0 π is = true) {i : ℕ} (hi : i ∈ is) :
    K.searchSubRest D q0 (π ++ [i]) = true :=
  List.all_eq_true.1 h i hi

/-- The Boolean check of the first search from the base dart `q0`, without
the potential conditions on the edges. -/
def searchCheckRest (q0 : ℕ) : Bool :=
  decide (K.pre (K.sclass q0) (K.left D (K.num D q0)) = 0) &&
    decide (K.d0 (K.sclass q0) (K.left D (K.num D q0)) = 0) &&
    K.searchSubRest D q0 []

theorem searchCheckRest_of_searchSubRest {q0 : ℕ}
    (hpre : K.pre (K.sclass q0) (K.left D (K.num D q0)) = 0)
    (hd0 : K.d0 (K.sclass q0) (K.left D (K.num D q0)) = 0)
    (h : K.searchSubRest D q0 [] = true) : K.searchCheckRest D q0 = true := by
  simp only [searchCheckRest, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hpre, hd0⟩, h⟩

/-- The second search from the base dart `q0`: all the closed walks through
its edge of at most `lim - sys` edges, through edges of at least its type. -/
def shortCheck (q0 : ℕ) : Bool :=
  ((K.searchDataRest D q0).short (K.num D q0) (K.okShort D)).dfs (K.lim - K.sys - 1)
    (K.right D (K.num D q0)) 1 (1 <<< K.right D (K.num D q0)) [K.num D q0] []

/-- The conditions for the base dart `q0`: valid potentials on the edges of at
least its type, and two successful searches. -/
def StartRestOK (q0 : ℕ) : Prop :=
  K.pre (K.sclass q0) (K.left D (K.num D q0)) = 0 ∧
    K.d0 (K.sclass q0) (K.left D (K.num D q0)) = 0 ∧
    (∀ i < K.nball, K.NearOK D (K.sclass q0) (q0 % K.per) (K.ball i)) ∧
    K.searchSubRest D q0 [] = true ∧ K.shortCheck D q0 = true

/-- The conditions for a base dart from its two searches and the potential
conditions of its class at the vertices of the region. -/
theorem startRestOK_of_searchCheck {q0 j t : ℕ} (hj : K.sclass q0 = j) (ht : t ≤ q0 % K.per)
    (h : K.searchCheckRest D q0 = true) (hshort : K.shortCheck D q0 = true)
    (hs : ∀ i < K.nball, K.NearOK D j t (K.ball i)) : K.StartRestOK D q0 := by
  subst hj
  simp only [searchCheckRest, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, fun i hi => (hs i hi).mono D K ht, h.2, hshort⟩

variable {D} in
/-- The certificate is valid in the regime of two cycles, with base darts
`q0 < per`. -/
structure ValidRest (hD : D.Valid) (per : ℕ) : Prop where
  graph : K.Graph D
  hper : K.per = per
  hsys : K.sys ≤ K.lim + 1
  hlim : K.lim < K.sys + 12
  square : ∀ u < D.nv, K.SquareOK D u
  /-- The restricted lattice has no parallel edges. -/
  nopar : (Tables.toTriangulation hD).NoPar ⟨K.c, graph.hc⟩
  /-- The signatures detect the homology of the restricted lattice. -/
  detects : (Tables.toTriangulation hD).Detects ⟨K.c, graph.hc⟩ fun q : Fin D.n => K.sig q.val
  /-- The two triangles of an edge have the same signature. -/
  sig_nb : ∀ q < D.n, K.sig (D.nb K.c q) = K.sig q
  slot : ∀ u < D.nv, K.SlotOK u
  start : ∀ q0 < per, q0 % K.per ≤ D.nb K.c q0 % K.per → K.StartRestOK D q0

end ColorTables

end Quantum.Stabilizer.ColorSurface
