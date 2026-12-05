module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.SearchTables
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.SubdivideLift
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Detect

/-!
# The per-color search certificate

`ColorTables` holds the certificate of `lt_chainWeight_of_search` for one
color `c` of a table triangulation, as functions on natural numbers (see the
module docstring of `SearchTables`). Nothing in it grows with the number of
triangles: the restricted lattice is read off the triangulation itself.

* An edge of the restricted lattice is named by the smaller of its two
  triangles (`num`, `Edge`), so there is no numbering of the edges.
* The steps at a vertex are found by walking around it (`Tables.starAdj`,
  `adj`), so there is no adjacency table. The walk around every vertex closes
  up after `deg` steps (`Tables.VertexOK`), which makes the list complete
  (`mem_adj_left`, `mem_adj_right`).
* The type of an edge is the smaller type of its two triangles (`etab`).
* The search potentials are stored for the vertices of a region around the
  base only (`slot`, `ball`) and take the default values `cap`, `cap`, `0`
  outside it. The conditions along the edges are checked at the vertices of
  the region (`NearOK`); an edge with both ends outside satisfies them
  trivially (`stepOK_of_near`).

`ColorTables.Valid` lists the conditions and the outcome of the cycle
searches, and `ColorTables.lt_chainWeight` (file `ColorTablesSound`) is the
resulting lower bound. That the signatures detect the homology and that the
restricted lattice has no parallel edges are hypotheses here: they are checked
on the tiling (`HomTables`) and pass to its subdivisions by theorems.

A closed walk found by a search is settled by its odd components (`okWalk`)
or by nested odd cuts (`okCut`). The search may run up to `lim < sys + 3`,
or up to `lim < sys + 5` when no vertex lies on a cycle of length four
(`SquareOK`, checked on the ranges `squareIn`).
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

namespace Tables

variable (D : Tables)

/-- The steps of the restricted lattice of the color `c` at a vertex, from the
walk around it that starts at the triangle `r` and crosses the sides of colors
`c` and `o` in turn: each of the `k` pairs of triangles met is an edge, named
by its smaller triangle, and its other end is the vertex of color `o`. -/
def starAdj (c o : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, r => (min r (D.nb c r), D.vtx o r) :: starAdj c o k (D.nb o (D.nb c r))

theorem length_starAdj (c o : ℕ) : ∀ (k r : ℕ), (D.starAdj c o k r).length = k
  | 0, _ => rfl
  | k + 1, r => by rw [starAdj, List.length_cons, length_starAdj c o k]

variable {D}

/-- Every triangle on the walk gives the step along its edge. -/
theorem mem_starAdj (hD : D.Valid) {c o : ℕ} (hc : c < 3) (ho : o < 3) (hoc : o ≠ c) (k : ℕ) :
    ∀ r, r < D.n → ∀ q, q ∈ D.rotListN c o (2 * k) r →
      (min q (D.nb c q), D.vtx o q) ∈ D.starAdj c o k r := by
  induction k with
  | zero =>
    intro r _ q hq
    exact absurd hq List.not_mem_nil
  | succ k ih =>
    intro r hr q hq
    have h1 : D.nb c r < D.n := (hD.at r hr c hc).1
    have h2 : D.nb o (D.nb c r) < D.n := (hD.at _ h1 o ho).1
    have h2k : 2 * (k + 1) = 2 * k + 2 := by omega
    rw [h2k] at hq
    have hlist : D.rotListN c o (2 * k + 2) r =
        r :: D.nb c r :: D.rotListN c o (2 * k) (D.nb o (D.nb c r)) := rfl
    rw [hlist, List.mem_cons, List.mem_cons] at hq
    change (min q (D.nb c q), D.vtx o q) ∈
      (min r (D.nb c r), D.vtx o r) :: D.starAdj c o k (D.nb o (D.nb c r))
    rcases hq with h | h | h
    · rw [h]
      exact List.mem_cons_self
    · have e1 : min (D.nb c r) (D.nb c (D.nb c r)) = min r (D.nb c r) := by
        rw [(hD.at r hr c hc).2.1, Nat.min_comm]
      have e2 : D.vtx o (D.nb c r) = D.vtx o r := (hD.at r hr c hc).2.2.2.2.2.1 o ho hoc
      rw [h, e1, e2]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ h2 q h)

/-- The triangles on the walk around a vertex lie at that vertex. -/
theorem vtx_of_mem_rotListN (hD : D.Valid) {x : ℕ} (hx : x < 3) (k : ℕ) :
    ∀ y z r : ℕ, y < 3 → z < 3 → y ≠ x → z ≠ x → r < D.n →
      ∀ q, q ∈ D.rotListN y z k r → q < D.n ∧ D.vtx x q = D.vtx x r := by
  induction k with
  | zero =>
    intro y z r _ _ _ _ _ q hq
    exact absurd hq List.not_mem_nil
  | succ k ih =>
    intro y z r hy hz hyx hzx hr q hq
    change q ∈ r :: D.rotListN z y k (D.nb y r) at hq
    rcases List.mem_cons.1 hq with h | h
    · rw [h]
      exact ⟨hr, rfl⟩
    · obtain ⟨h1, h2⟩ := ih z y (D.nb y r) hz hy hzx hyx (hD.at r hr y hy).1 q h
      exact ⟨h1, h2.trans ((hD.at r hr y hy).2.2.2.2.2.1 x hx (Ne.symm hyx))⟩

/-- Every triangle at a vertex is on the walk around it. -/
theorem mem_rotListN (hD : D.Valid) {deg : ℕ → ℕ} {v : ℕ} (hv : D.VertexOK deg v)
    {y z : ℕ} (hy : y < 3) (hz : z < 3) (hyx : y ≠ D.col v) (hzx : z ≠ D.col v) (hyz : y ≠ z)
    {q : ℕ} (hq : q < D.n) (hqv : D.vtx (D.col v) q = v) :
    q ∈ D.rotListN y z (deg v) (D.lrep v) := by
  obtain ⟨hl, hc, hvv, hpos, heven, hrot⟩ := hv
  let r : Fin D.n := ⟨D.lrep v, hl⟩
  let xF : Fin 3 := ⟨D.col v, hc⟩
  let yF : Fin 3 := ⟨y, hy⟩
  let zF : Fin 3 := ⟨z, hz⟩
  have hclose' : (toTriangulation hD).rotEnd yF zF (deg v) r = r :=
    Fin.ext ((val_rotEnd hD yF zF _ r).trans (hrot y hy z hz hyx hzx hyz))
  have hmem := (ColorTriangulation.mem_rotList_iff (T := toTriangulation hD) (a := yF)
    (b := zF) (c := xF) (fun h => hyx (congrArg Fin.val h)) (fun h => hzx (congrArg Fin.val h))
    (fun h => hyz (congrArg Fin.val h)) hpos heven hclose' (⟨q, hq⟩ : Fin D.n)).2
    (Fin.ext (hqv.trans hvv.symm))
  rw [← map_val_rotList hD yF zF _ r]
  exact List.mem_map_of_mem hmem

end Tables

/-- The vertices of a list as a set of bits: bit `f + 1` for the vertex `f`. -/
def maskOf (l : List ℕ) : ℕ :=
  l.foldr (fun f m => Nat.lor m (Nat.shiftLeft 1 (f + 1))) 0

theorem testBit_maskOf {k : ℕ} : ∀ {l : List ℕ}, (maskOf l).testBit (k + 1) = true ↔ k ∈ l
  | [] => by simp [maskOf]
  | f :: l => by
    change ((maskOf l ||| 1 <<< (f + 1)).testBit (k + 1)) = true ↔ _
    rw [Nat.testBit_or, Nat.one_shiftLeft, Nat.testBit_two_pow, Bool.or_eq_true,
      decide_eq_true_eq, testBit_maskOf, List.mem_cons]
    exact ⟨fun h => h.elim Or.inr fun h => Or.inl (Nat.succ_injective h).symm,
      fun h => h.elim (fun h => Or.inr (congrArg Nat.succ h.symm)) Or.inl⟩

/-- The search certificate for one color, on natural-number codes. -/
structure ColorTables where
  /-- The color whose restriction is bounded. -/
  c : ℕ
  /-- The color of the left ends of the edges of the restricted lattice. -/
  a : ℕ
  /-- The color of the right ends. -/
  b : ℕ
  /-- The signature of the edge of a triangle. -/
  sig : ℕ → ℕ
  /-- The number of triangles around a vertex. -/
  deg : ℕ → ℕ
  /-- A bound on the number of edges at a vertex. -/
  dmax : ℕ
  /-- The weight to exclude. -/
  lim : ℕ
  /-- The restricted systole. -/
  sys : ℕ
  /-- The number of base triangles: the type of a triangle is its number
  modulo `per`, which the automorphisms preserve. -/
  per : ℕ
  /-- The class of a base dart: base darts whose edges start at the same vertex
  share their potentials. -/
  sclass : ℕ → ℕ
  /-- The slot of a vertex in the stored region, counted from one; zero
  outside the region. -/
  slot : ℕ → ℕ
  /-- The number of vertices of the stored region. -/
  nball : ℕ
  /-- The vertex of the slot `i + 1`. -/
  ball : ℕ → ℕ
  /-- The value of the two potentials outside the region. -/
  cap : ℕ
  /-- The distance potential of a class of base darts, by slot. -/
  d0t : ℕ → ℕ → ℕ
  /-- The second potential of a class of base darts, by slot. -/
  d1t : ℕ → ℕ → ℕ
  /-- The reference signatures of a class of base darts, by slot. -/
  pret : ℕ → ℕ → ℕ

namespace ColorTables

variable (D : Tables) (K : ColorTables)

/-- The edge of a triangle: the smaller of its two triangles. -/
def num (q : ℕ) : ℕ := min q (D.nb K.c q)

/-- The left end of an edge. -/
def left (e : ℕ) : ℕ := D.vtx K.a e

/-- The right end of an edge. -/
def right (e : ℕ) : ℕ := D.vtx K.b e

/-- The face on the side of the chosen dart. -/
def faceL (e : ℕ) : ℕ := D.vtx K.c e

/-- The face on the other side. -/
def faceR (e : ℕ) : ℕ := D.vtx K.c (D.nb K.c e)

/-- The type of an edge: the smaller type of its two darts. The search from a
base dart only crosses edges of at least its type. -/
def etab (e : ℕ) : ℕ := min (e % K.per) (D.nb K.c e % K.per)

/-- The steps of the restricted lattice at a vertex: (edge, other end). -/
def adj (v : ℕ) : List (ℕ × ℕ) :=
  (if D.col v = K.a then D.starAdj K.c K.b (K.deg v / 2) (D.lrep v)
    else D.starAdj K.c K.a (K.deg v / 2) (D.lrep v)).take K.dmax

theorem length_adj_le (v : ℕ) : (K.adj D v).length ≤ K.dmax := by
  rw [adj, List.length_take]
  exact Nat.min_le_left _ _

/-- The distance potential of the searches of a class of base darts. -/
def d0 (j u : ℕ) : ℕ := if K.slot u = 0 then K.cap else K.d0t j (K.slot u - 1)

/-- The second potential of the searches of a class of base darts. -/
def d1 (j u : ℕ) : ℕ := if K.slot u = 0 then K.cap else K.d1t j (K.slot u - 1)

/-- The reference signatures of the searches of a class of base darts. -/
def pre (j u : ℕ) : ℕ := if K.slot u = 0 then 0 else K.pret j (K.slot u - 1)

theorem d0_out (j : ℕ) {u : ℕ} (h : K.slot u = 0) : K.d0 j u = K.cap := by
  rw [d0, ite_eq_left h]

theorem d1_out (j : ℕ) {u : ℕ} (h : K.slot u = 0) : K.d1 j u = K.cap := by
  rw [d1, ite_eq_left h]

theorem pre_out (j : ℕ) {u : ℕ} (h : K.slot u = 0) : K.pre j u = 0 := by
  rw [pre, ite_eq_left h]

/-- The condition on the slot of a vertex: a vertex of the region is listed in
`ball`. -/
def SlotOK (u : ℕ) : Prop := K.slot u = 0 ∨ (K.slot u ≤ K.nball ∧ K.ball (K.slot u - 1) = u)

/-- The potential conditions along a step from `u` to `v` with signature
`sg`, for the searches of the class `j` of base darts. -/
def StepOK (j u v sg : ℕ) : Prop :=
  K.d0 j u ≤ K.d0 j v + 1 ∧
    K.d1 j u ≤ (if K.pre j u ^^^ sg = K.pre j v then K.d1 j v else K.d0 j v) + 1

/-- The two sides of the edges of `acc` whose left side lies in the set `N`
(bit `f + 1` for the vertex `f`). -/
def facesOf (N : ℕ) (acc : List ℕ) : List ℕ :=
  acc.foldr (fun e l => if Nat.testBit N (K.faceL D e + 1) then
    K.faceL D e :: K.faceR D e :: l else l) []

/-- The set `N` is closed under the edges of `acc` and contains an odd number
of them. -/
def cutOK (N : ℕ) (acc : List ℕ) : Bool :=
  (acc.all fun e => Nat.testBit N (K.faceL D e + 1) == Nat.testBit N (K.faceR D e + 1)) &&
    Nat.beq ((acc.countP fun e => Nat.testBit N (K.faceL D e + 1)) % 2) 1

/-- Every neighbor, in the shrunk lattice, of a vertex of the list `l` lies in
the set `N`: the neighbors of a vertex are found by walking around it. -/
def nbrOK (l : List ℕ) (N : ℕ) : Bool :=
  l.all fun f => (D.rotListN K.a K.b (K.deg f) (D.lrep f)).all fun q =>
    Nat.testBit N (D.vtx K.c (D.nb K.c q) + 1)

/-- A candidate for the next cut: the vertices of `l` with all their
neighbors, a neighbor on the walk coming with its whole component. An
untrusted computation; `cutsFrom` checks what it uses. -/
def grow (comps l acc : List ℕ) : List ℕ :=
  (l.foldl (fun (s : ℕ × List ℕ) f =>
    (D.rotListN K.a K.b (K.deg f) (D.lrep f)).foldl (fun (s : ℕ × List ℕ) q =>
      if Nat.testBit s.1 (D.vtx K.c (D.nb K.c q) + 1) then s
      else match comps.find? fun cmp => Nat.testBit cmp (D.vtx K.c (D.nb K.c q) + 1) with
        | some cmp => (Nat.lor s.1 cmp, K.facesOf D cmp acc ++ s.2)
        | none => (Nat.lor s.1 (Nat.shiftLeft 1 (D.vtx K.c (D.nb K.c q) + 1)),
            D.vtx K.c (D.nb K.c q) :: s.2)) s) (maskOf l, l)).2

/-- `r` further nested odd cuts above the list `l` of vertices: each is closed
under the edges of the walk, contains an odd number of them, and contains the
previous cut with all its neighbors. -/
def cutsFrom (comps acc : List ℕ) : ℕ → List ℕ → Bool
  | 0, _ => true
  | r + 1, l =>
    K.cutOK D (maskOf (K.grow D comps l acc)) acc &&
      (l.all fun f => Nat.testBit (maskOf (K.grow D comps l acc)) (f + 1)) &&
      K.nbrOK D l (maskOf (K.grow D comps l acc)) &&
      cutsFrom comps acc r (K.grow D comps l acc)

/-- The check of a closed walk by nested odd cuts: an odd component of the
walk, then `(lim - length) / 2` times the previous cut with its neighbors,
each again closed and odd. Every cut is left by an edge with two darts, so
`r` cuts cost `2 r`, which with the length of the walk exceeds `lim`. -/
def okCut (acc comps : List ℕ) : Bool :=
  Nat.ble K.sys acc.length &&
    comps.any fun cmp => Nat.testBit cmp 0 &&
      K.cutOK D (maskOf (K.facesOf D cmp acc)) acc &&
      K.cutsFrom D comps acc ((K.lim - acc.length) / 2) (K.facesOf D cmp acc)

/-- The cuts that a successful `cutsFrom` has checked, as lists of vertices. -/
theorem exists_cuts_of_cutsFrom {comps acc : List ℕ} : ∀ (r : ℕ) (l : List ℕ),
    K.cutsFrom D comps acc r l = true →
    ∃ L : ℕ → List ℕ, L 0 = l ∧ ∀ j < r,
      K.cutOK D (maskOf (L (j + 1))) acc = true ∧ (∀ f ∈ L j, f ∈ L (j + 1)) ∧
        K.nbrOK D (L j) (maskOf (L (j + 1))) = true
  | 0, l, _ => ⟨fun _ => l, rfl, fun j hj => absurd hj (Nat.not_lt_zero j)⟩
  | r + 1, l, h => by
    rw [cutsFrom, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
    obtain ⟨L, hL0, hL⟩ := exists_cuts_of_cutsFrom r _ h4
    refine ⟨fun j => j.casesOn l L, rfl, fun j hj => ?_⟩
    cases j with
    | zero =>
      change K.cutOK D (maskOf (L 0)) acc = true ∧ (∀ f ∈ l, f ∈ L 0) ∧
        K.nbrOK D l (maskOf (L 0)) = true
      rw [hL0]
      exact ⟨h1, fun f hf => testBit_maskOf.1 (List.all_eq_true.1 h2 f hf), h3⟩
    | succ j => exact hL j (Nat.lt_of_succ_lt_succ hj)

/-- The vertices two steps away from `u` in the restricted lattice: through
each edge at `u`, then each other edge at its end. -/
def twoStep (u : ℕ) : List ℕ :=
  (K.adj D u).flatMap fun p =>
    ((K.adj D p.2).filter fun p' => !(Nat.beq p'.1 p.1)).map Prod.snd

/-- The vertex `u`, if it is a left end of edges, lies on no cycle of length
four of the restricted lattice: no vertex is reached from `u` by two different
paths of two edges. -/
def SquareOK (u : ℕ) : Prop := D.col u ≠ K.a ∨ (K.twoStep D u).Nodup

/-- The search data of the base dart `q0`: the search only crosses edges of at
least the type of `q0`. -/
def searchData (q0 : ℕ) : SearchData where
  adj := fun v => (K.adj D v).filter fun st => Nat.ble (q0 % K.per) (K.etab D st.1)
  sig := K.sig
  s := K.left D (K.num D q0)
  d0 := K.d0 (K.sclass q0)
  d1 := K.d1 (K.sclass q0)
  pre := K.pre (K.sclass q0)
  step := fun aux e => addComp aux (K.faceL D e) (K.faceR D e)
  ok := fun acc aux => okWalk K.lim K.sys (K.faceL D) (K.faceR D) acc aux || K.okCut D acc aux

/-- The potential conditions of the class `j` at the edges at the vertex `u`
of type at least `t`, in both directions. -/
def NearOK (j t u : ℕ) : Prop :=
  ∀ st ∈ K.adj D u, K.etab D st.1 < t ∨
    (K.StepOK j u st.2 (K.sig st.1) ∧ K.StepOK j st.2 u (K.sig st.1))

/-- The conditions for the base dart `q0`: valid potentials on the edges of at
least its type, and a successful search. -/
def StartOK (q0 : ℕ) : Prop :=
  K.pre (K.sclass q0) (K.left D (K.num D q0)) = 0 ∧
    K.d0 (K.sclass q0) (K.left D (K.num D q0)) = 0 ∧
    (∀ i < K.nball, K.NearOK D (K.sclass q0) (q0 % K.per) (K.ball i)) ∧
    (K.searchData D q0).dfs (K.lim - 1) (K.right D (K.num D q0)) (K.sig (K.num D q0))
      (1 <<< K.right D (K.num D q0)) [K.num D q0]
      (addComp [] (K.faceL D (K.num D q0)) (K.faceR D (K.num D q0))) = true

instance (u : ℕ) : Decidable (K.SlotOK u) := by
  unfold SlotOK
  infer_instance

instance (q0 u v sg : ℕ) : Decidable (K.StepOK q0 u v sg) := by
  unfold StepOK
  infer_instance

instance (j t u : ℕ) : Decidable (K.NearOK D j t u) := by
  unfold NearOK
  infer_instance

instance (u : ℕ) : Decidable (K.SquareOK D u) := by
  unfold SquareOK
  infer_instance

/-- What the certificate uses of the triangulation: three colors, the walks
around the vertices, and the bound on the degrees. -/
structure Graph : Prop where
  hc : K.c < 3
  ha : K.a < 3
  hb : K.b < 3
  hac : K.a ≠ K.c
  hbc : K.b ≠ K.c
  hab : K.a ≠ K.b
  vertex : ∀ v < D.nv, D.VertexOK K.deg v
  hdeg : ∀ v < D.nv, K.deg v ≤ 2 * K.dmax

variable {D} in
/-- The certificate is valid, with base darts `q0 < per`. -/
structure Valid (hD : D.Valid) (per : ℕ) : Prop where
  graph : K.Graph D
  hper : K.per = per
  hsys : K.sys ≤ K.lim + 1
  hlim : K.lim < K.sys + 3 ∨ (K.lim < K.sys + 5 ∧ ∀ u < D.nv, K.SquareOK D u)
  /-- The restricted lattice has no parallel edges. -/
  nopar : (Tables.toTriangulation hD).NoPar ⟨K.c, graph.hc⟩
  /-- The signatures detect the homology of the restricted lattice. -/
  detects : (Tables.toTriangulation hD).Detects ⟨K.c, graph.hc⟩ fun q : Fin D.n => K.sig q.val
  /-- The two triangles of an edge have the same signature. -/
  sig_nb : ∀ q < D.n, K.sig (D.nb K.c q) = K.sig q
  slot : ∀ u < D.nv, K.SlotOK u
  start : ∀ q0 < per, q0 % K.per ≤ D.nb K.c q0 % K.per → K.StartOK D q0

/-- The Boolean check of `SlotOK` on a range of vertices. -/
def slotIn (lo hi : ℕ) : Bool := allIn lo hi fun u => decide (K.SlotOK u)

theorem ok_of_slotIn {lo hi : ℕ} (h : K.slotIn lo hi = true) :
    ∀ u, lo ≤ u → u < hi → K.SlotOK u := forall_of_allIn h

/-- The Boolean check of `SquareOK` on a range of vertices. -/
def squareIn (lo hi : ℕ) : Bool := allIn lo hi fun u => decide (K.SquareOK D u)

theorem ok_of_squareIn {lo hi : ℕ} (h : K.squareIn D lo hi = true) :
    ∀ u, lo ≤ u → u < hi → K.SquareOK D u := forall_of_allIn h

/-- The Boolean check of the potential conditions of the class `j`, for the
edges of type at least `t`, at a range of vertices of the region. -/
def nearIn (j t lo hi : ℕ) : Bool :=
  allIn lo hi fun i => decide (K.NearOK D j t (K.ball i))

theorem ok_of_nearIn {j t lo hi : ℕ} (h : K.nearIn D j t lo hi = true) :
    ∀ i, lo ≤ i → i < hi → K.NearOK D j t (K.ball i) := forall_of_allIn h

/-- The Boolean check of the search from the base dart `q0`, without the
potential conditions on the edges. -/
def searchCheck (q0 : ℕ) : Bool :=
  decide (K.pre (K.sclass q0) (K.left D (K.num D q0)) = 0) &&
    decide (K.d0 (K.sclass q0) (K.left D (K.num D q0)) = 0) &&
    (K.searchData D q0).dfs (K.lim - 1) (K.right D (K.num D q0)) (K.sig (K.num D q0))
      (1 <<< K.right D (K.num D q0)) [K.num D q0]
      (addComp [] (K.faceL D (K.num D q0)) (K.faceR D (K.num D q0)))

/-- The potential conditions for the edges of at least some type hold for the
edges of at least any larger type. -/
theorem NearOK.mono {j t t' u : ℕ} (h : K.NearOK D j t u) (ht : t ≤ t') : K.NearOK D j t' u :=
  fun st hst => (h st hst).imp_left fun h' => Nat.lt_of_lt_of_le h' ht

/-- The conditions for a base dart from its search and the potential
conditions of its class at the vertices of the region, which may be those of
a smaller type. -/
theorem startOK_of_searchCheck {q0 j t : ℕ} (hj : K.sclass q0 = j) (ht : t ≤ q0 % K.per)
    (h : K.searchCheck D q0 = true)
    (hs : ∀ i < K.nball, K.NearOK D j t (K.ball i)) : K.StartOK D q0 := by
  subst hj
  simp only [searchCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, fun i hi => (hs i hi).mono D K ht, h.2⟩

/-- The search from the base dart `q0` below a path of branch choices (see
`SearchData.dfsSub`). -/
def searchSub (q0 : ℕ) (π : List ℕ) : Bool :=
  (K.searchData D q0).dfsSub π (K.lim - 1) (K.right D (K.num D q0)) (K.sig (K.num D q0))
    (1 <<< K.right D (K.num D q0)) [K.num D q0]
    (addComp [] (K.faceL D (K.num D q0)) (K.faceR D (K.num D q0)))

/-- A search below a path succeeds if it succeeds below each of its branches.
This cuts a long search into several kernel checks. -/
theorem searchSub_of_children {q0 : ℕ} {π : List ℕ}
    (h : ∀ i < K.dmax, K.searchSub D q0 (π ++ [i]) = true) :
    K.searchSub D q0 π = true :=
  (K.searchData D q0).dfsSub_of_children
    (fun v => (List.length_filter_le _ _).trans (K.length_adj_le D v)) π _ _ _ _ _ _ h

/-- The searches below several branches of a path at once. -/
def searchSubs (q0 : ℕ) (π is : List ℕ) : Bool :=
  is.all fun i => K.searchSub D q0 (π ++ [i])

theorem searchSub_of_searchSubs {q0 : ℕ} {π is : List ℕ}
    (h : K.searchSubs D q0 π is = true) {i : ℕ} (hi : i ∈ is) :
    K.searchSub D q0 (π ++ [i]) = true :=
  List.all_eq_true.1 h i hi

/-- The check of a base dart from the search below the empty path. -/
theorem searchCheck_of_searchSub {q0 : ℕ}
    (hpre : K.pre (K.sclass q0) (K.left D (K.num D q0)) = 0)
    (hd0 : K.d0 (K.sclass q0) (K.left D (K.num D q0)) = 0)
    (h : K.searchSub D q0 [] = true) : K.searchCheck D q0 = true := by
  simp only [searchCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hpre, hd0⟩, h⟩

/-! ## The restricted lattice of the tables -/

variable {D K}

/-- The steps at a vertex of the color `a`. -/
theorem adj_of_col_eq (hK : K.Graph D) {v : ℕ} (hv : v < D.nv) (hcol : D.col v = K.a) :
    K.adj D v = D.starAdj K.c K.b (K.deg v / 2) (D.lrep v) := by
  rw [adj, ite_eq_left hcol]
  refine List.take_of_length_le ?_
  rw [Tables.length_starAdj]
  have := hK.hdeg v hv
  omega

/-- The steps at a vertex of another color. -/
theorem adj_of_col_ne (hK : K.Graph D) {v : ℕ} (hv : v < D.nv) (hcol : D.col v ≠ K.a) :
    K.adj D v = D.starAdj K.c K.a (K.deg v / 2) (D.lrep v) := by
  rw [adj, ite_eq_right hcol]
  refine List.take_of_length_le ?_
  rw [Tables.length_starAdj]
  have := hK.hdeg v hv
  omega

/-- The edge of a triangle is a step at its vertex of color `a`. -/
theorem mem_adj_left (hD : D.Valid) (hK : K.Graph D) {q : ℕ} (hq : q < D.n) :
    (K.num D q, K.right D q) ∈ K.adj D (K.left D q) := by
  have hv : D.vtx K.a q < D.nv := (hD.at q hq K.a hK.ha).2.2.2.1
  have hcol : D.col (D.vtx K.a q) = K.a := (hD.at q hq K.a hK.ha).2.2.2.2.1
  have hV := hK.vertex _ hv
  have hmem : q ∈ D.rotListN K.c K.b (K.deg (D.vtx K.a q)) (D.lrep (D.vtx K.a q)) :=
    Tables.mem_rotListN hD hV hK.hc hK.hb (fun h => hK.hac (hcol.symm.trans h.symm))
      (fun h => hK.hab (hcol.symm.trans h.symm)) (Ne.symm hK.hbc) hq
      (congrArg (fun x => D.vtx x q) hcol)
  have heven : K.deg (D.vtx K.a q) = 2 * (K.deg (D.vtx K.a q) / 2) := by
    have := hV.2.2.2.2.1
    omega
  rw [heven] at hmem
  change (min q (D.nb K.c q), D.vtx K.b q) ∈ K.adj D (D.vtx K.a q)
  rw [adj_of_col_eq hK hv hcol]
  exact Tables.mem_starAdj hD hK.hc hK.hb hK.hbc _ _ hV.1 q hmem

/-- The edge of a triangle is a step at its vertex of color `b`. -/
theorem mem_adj_right (hD : D.Valid) (hK : K.Graph D) {q : ℕ} (hq : q < D.n) :
    (K.num D q, K.left D q) ∈ K.adj D (K.right D q) := by
  have hv : D.vtx K.b q < D.nv := (hD.at q hq K.b hK.hb).2.2.2.1
  have hcol : D.col (D.vtx K.b q) = K.b := (hD.at q hq K.b hK.hb).2.2.2.2.1
  have hV := hK.vertex _ hv
  have hmem : q ∈ D.rotListN K.c K.a (K.deg (D.vtx K.b q)) (D.lrep (D.vtx K.b q)) :=
    Tables.mem_rotListN hD hV hK.hc hK.ha (fun h => hK.hbc (hcol.symm.trans h.symm))
      (fun h => hK.hab (h.trans hcol)) (Ne.symm hK.hac) hq
      (congrArg (fun x => D.vtx x q) hcol)
  have heven : K.deg (D.vtx K.b q) = 2 * (K.deg (D.vtx K.b q) / 2) := by
    have := hV.2.2.2.2.1
    omega
  rw [heven] at hmem
  change (min q (D.nb K.c q), D.vtx K.a q) ∈ K.adj D (D.vtx K.b q)
  rw [adj_of_col_ne hK hv (fun h => hK.hab (h.symm.trans hcol))]
  exact Tables.mem_starAdj hD hK.hc hK.ha hK.hac _ _ hV.1 q hmem

/-- Every triangle is on the walk around its vertex of color `c`. -/
theorem mem_rot (hD : D.Valid) (hK : K.Graph D) {q : ℕ} (hq : q < D.n) :
    q ∈ D.rotListN K.a K.b (K.deg (D.vtx K.c q)) (D.lrep (D.vtx K.c q)) := by
  have hv : D.vtx K.c q < D.nv := (hD.at q hq K.c hK.hc).2.2.2.1
  have hcol : D.col (D.vtx K.c q) = K.c := (hD.at q hq K.c hK.hc).2.2.2.2.1
  exact Tables.mem_rotListN hD (hK.vertex _ hv) hK.ha hK.hb
    (fun h => hK.hac (h.trans hcol)) (fun h => hK.hbc (h.trans hcol)) hK.hab hq
    (congrArg (fun x => D.vtx x q) hcol)

/-- The triangles on the walk around a vertex of color `c` lie at it. -/
theorem vtx_of_mem_rot (hD : D.Valid) (hK : K.Graph D) {f : ℕ} (hf : f < D.nv)
    (hcol : D.col f = K.c) {q : ℕ}
    (hq : q ∈ D.rotListN K.a K.b (K.deg f) (D.lrep f)) : q < D.n ∧ D.vtx K.c q = f := by
  obtain ⟨hl, -, hvv, -⟩ := hK.vertex f hf
  obtain ⟨h1, h2⟩ := Tables.vtx_of_mem_rotListN hD hK.hc _ _ _ _ hK.ha hK.hb hK.hac hK.hbc hl q hq
  rw [hcol] at hvv
  exact ⟨h1, h2.trans hvv⟩

/-- **The potential conditions hold along every edge**, once they are checked
at the vertices of the stored region. -/
theorem stepOK_of_near (hD : D.Valid) (hK : K.Graph D) (hslot : ∀ u < D.nv, K.SlotOK u)
    {j t : ℕ} (hnear : ∀ i < K.nball, K.NearOK D j t (K.ball i)) {q : ℕ} (hq : q < D.n)
    (ht : t ≤ K.etab D (K.num D q)) :
    K.StepOK j (K.left D q) (K.right D q) (K.sig (K.num D q)) ∧
      K.StepOK j (K.right D q) (K.left D q) (K.sig (K.num D q)) := by
  have hu : K.left D q < D.nv := (hD.at q hq K.a hK.ha).2.2.2.1
  have hv : K.right D q < D.nv := (hD.at q hq K.b hK.hb).2.2.2.1
  have hat : ∀ w < D.nv, K.slot w ≠ 0 → K.NearOK D j t w := by
    intro w hw h0
    rcases hslot w hw with h | ⟨h1, h2⟩
    · exact absurd h h0
    · have h3 := hnear (K.slot w - 1) (by omega)
      rwa [h2] at h3
  by_cases h1 : K.slot (K.left D q) = 0
  · by_cases h2 : K.slot (K.right D q) = 0
    · unfold StepOK
      rw [K.d0_out j h1, K.d0_out j h2, K.d1_out j h1, K.d1_out j h2, K.pre_out j h1,
        K.pre_out j h2]
      refine ⟨⟨Nat.le_add_right _ 1, ?_⟩, ⟨Nat.le_add_right _ 1, ?_⟩⟩ <;> split_ifs <;>
        exact Nat.le_add_right _ 1
    · rcases hat _ hv h2 _ (mem_adj_right hD hK hq) with h | h
      · exact absurd h (not_lt.2 ht)
      · exact ⟨h.2, h.1⟩
  · rcases hat _ hu h1 _ (mem_adj_left hD hK hq) with h | h
    · exact absurd h (not_lt.2 ht)
    · exact h

/-! ## The edges as a type -/

/-- The edges of the restricted lattice of the color `c`: the triangles that
are smaller than the triangle across their side of color `c`. -/
abbrev Edge (D : Tables) (c : ℕ) : Type := {q : Fin D.n // q.val < D.nb c q.val}

/-- The edge of a triangle. -/
def edgeNum (hD : D.Valid) {c : ℕ} (hc : c < 3) (q : Fin D.n) : Edge D c :=
  if h : q.val < D.nb c q.val then ⟨q, h⟩
  else ⟨⟨D.nb c q.val, (hD.at q q.2 c hc).1⟩, by
    change D.nb c q.val < D.nb c (D.nb c q.val)
    rw [(hD.at q q.2 c hc).2.1]
    have := (hD.at q q.2 c hc).2.2.1
    omega⟩

theorem edgeNum_val (hD : D.Valid) {c : ℕ} (hc : c < 3) (q : Fin D.n) :
    (edgeNum hD hc q).1.val = min q.val (D.nb c q.val) := by
  unfold edgeNum
  split_ifs with h
  · exact (Nat.min_eq_left (Nat.le_of_lt h)).symm
  · exact (Nat.min_eq_right (Nat.not_lt.1 h)).symm

/-- The naming of the edges by their smaller triangles. -/
def edgeSection (hD : D.Valid) {c : ℕ} (hc : c < 3) :
    EdgeSection (Tables.toTriangulation hD) ⟨c, hc⟩ (Edge D c) where
  num := edgeNum hD hc
  dart := fun e => e.1
  num_dart := fun e => Subtype.ext (Fin.ext
    ((edgeNum_val hD hc e.1).trans (Nat.min_eq_left (Nat.le_of_lt e.2))))
  num_nb := fun q : Fin D.n => Subtype.ext (Fin.ext (by
    rw [edgeNum_val, edgeNum_val]
    change min (D.nb c q.val) (D.nb c (D.nb c q.val)) = min q.val (D.nb c q.val)
    rw [(hD.at q q.2 c hc).2.1, Nat.min_comm]))
  dart_num := fun q : Fin D.n => by
    by_cases h : q.val < D.nb c q.val
    · exact Or.inl (Fin.ext ((edgeNum_val hD hc q).trans (Nat.min_eq_left (Nat.le_of_lt h))))
    · exact Or.inr (Fin.ext
        ((edgeNum_val hD hc q).trans (Nat.min_eq_right (Nat.not_lt.1 h))))

end ColorTables

end Quantum.Stabilizer.ColorSurface
