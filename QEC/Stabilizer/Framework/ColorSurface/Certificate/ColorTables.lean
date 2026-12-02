module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.SearchTables

/-!
# The per-color certificate as tables

`ColorTables` holds the certificate of `lt_chainWeight_of_search` for one
color of a table triangulation, as functions on natural numbers (see the
module docstring of `SearchTables`). `ColorTables.Valid` lists its local
conditions and the outcome of the cycle searches, `ColorTables.check` is the
Boolean form evaluated by the kernel, and `ColorTables.lt_chainWeight` is the
resulting lower bound.

The condition that the signatures vanish on the boundary of every face is
checked face by face (`StarOK`): the walk around the vertex lists its
triangles, and the signatures of their edges must cancel. The conditions are
checked on ranges (`edgeIn`, `dartIn`, `vertexIn`, `starIn`), one
kernel-checked theorem per range, so that no single check runs for long.

A closed walk found by a search is settled by its odd components (`okWalk`)
or by nested odd cuts (`okCut`). The search may run up to `lim < sys + 3`,
or up to `lim < sys + 5` when no vertex lies on a cycle of length four
(`SquareOK`, checked on the ranges `squareIn`).
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

/-- Decode `k` adjacency records from the low bits of `r`: a valid bit, an
edge in `we` bits and a vertex in `wv` bits each. -/
def unpackAdjGo (we wv : ℕ) : ℕ → ℕ → List (ℕ × ℕ)
  | 0, _ => []
  | k + 1, r =>
    if Nat.land r 1 = 1 then
      (Nat.land (Nat.shiftRight r 1) (2 ^ we - 1),
        Nat.land (Nat.shiftRight r (1 + we)) (2 ^ wv - 1)) ::
        unpackAdjGo we wv k (Nat.shiftRight r (1 + we + wv))
    else unpackAdjGo we wv k (Nat.shiftRight r (1 + we + wv))

/-- The adjacency list of the vertex `v` in a packed table with `dmax` records
per vertex. -/
def unpackAdj (tab we wv dmax v : ℕ) : List (ℕ × ℕ) :=
  unpackAdjGo we wv dmax
    (Nat.land (Nat.shiftRight tab (dmax * (1 + we + wv) * v)) (2 ^ (dmax * (1 + we + wv)) - 1))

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

/-- At most `k` records are decoded. -/
theorem length_unpackAdjGo_le (we wv : ℕ) : ∀ k r, (unpackAdjGo we wv k r).length ≤ k
  | 0, _ => Nat.le_refl 0
  | k + 1, r => by
    rw [unpackAdjGo]
    split_ifs
    · exact Nat.succ_le_succ (length_unpackAdjGo_le we wv k _)
    · exact (length_unpackAdjGo_le we wv k _).trans (Nat.le_succ k)

/-- The certificate for one color, on natural-number codes. -/
structure ColorTables where
  /-- The color whose restriction is bounded. -/
  c : ℕ
  /-- The color of the left ends of the edges of the restricted lattice. -/
  a : ℕ
  /-- The color of the right ends. -/
  b : ℕ
  /-- The number of `c`-edges. -/
  ne : ℕ
  /-- The edge of a dart. -/
  num : ℕ → ℕ
  /-- The chosen dart of an edge. -/
  dart : ℕ → ℕ
  /-- The signature of an edge. -/
  sig : ℕ → ℕ
  /-- The number of triangles around a vertex of color `c`. -/
  deg : ℕ → ℕ
  /-- Cotree: one more than the parent edge of a vertex of color `c`, or `0`. -/
  par : ℕ → ℕ
  /-- Cotree: the position of a vertex of color `c`. -/
  pos : ℕ → ℕ
  /-- Tree: one more than the parent edge of a vertex, or `0`. -/
  up : ℕ → ℕ
  /-- Tree: the depth of a vertex. -/
  depth : ℕ → ℕ
  /-- The kind of an edge: `0` cotree, `1` tree, `2` owner of a bit. -/
  kind : ℕ → ℕ
  /-- The witness of the kind: a vertex, or the bit owned. -/
  wit : ℕ → ℕ
  /-- The edge that owns a bit. -/
  loEdge : ℕ → ℕ
  /-- The steps of the restricted lattice at a vertex: (edge, other end). -/
  adj : ℕ → List (ℕ × ℕ)
  /-- The weight to exclude. -/
  lim : ℕ
  /-- The restricted systole. -/
  sys : ℕ
  /-- The number of base triangles: the type of a triangle is its number
  modulo `per`, which the automorphisms preserve. -/
  per : ℕ
  /-- The type of an edge: at least the smaller type of its two darts. The
  search from a base dart only crosses edges of at least its type. -/
  etab : ℕ → ℕ
  /-- The class of a base dart: base darts whose edges start at the same vertex
  share their potentials. -/
  sclass : ℕ → ℕ
  /-- The distance potential of the searches of a class of base darts. -/
  d0 : ℕ → ℕ → ℕ
  /-- The second potential of the searches of a class of base darts. -/
  d1 : ℕ → ℕ → ℕ
  /-- The reference signatures of the searches of a class of base darts. -/
  pre : ℕ → ℕ → ℕ

namespace ColorTables

variable (D : Tables) (K : ColorTables)

/-- The left end of an edge. -/
def left (e : ℕ) : ℕ := D.vtx K.a (K.dart e)

/-- The right end of an edge. -/
def right (e : ℕ) : ℕ := D.vtx K.b (K.dart e)

/-- The face on the side of the chosen dart. -/
def faceL (e : ℕ) : ℕ := D.vtx K.c (K.dart e)

/-- The face on the other side. -/
def faceR (e : ℕ) : ℕ := D.vtx K.c (D.nb K.c (K.dart e))

/-- The local conditions at an edge. -/
def EdgeOK (e : ℕ) : Prop :=
  K.dart e < D.n ∧ K.num (K.dart e) = e ∧
    (e + 1 < K.ne → K.left D e * D.nv + K.right D e <
      K.left D (e + 1) * D.nv + K.right D (e + 1)) ∧
    (e, K.right D e) ∈ K.adj (K.left D e) ∧ (e, K.left D e) ∈ K.adj (K.right D e) ∧
    ((K.kind e = 0 ∧ K.wit e < D.nv ∧ K.par (K.wit e) = e + 1) ∨
      (K.kind e = 1 ∧ K.wit e < D.nv ∧ K.up (K.wit e) = e + 1 ∧ K.sig e = 0) ∨
      (K.kind e = 2 ∧ K.sig e = 2 ^ K.wit e ∧ K.loEdge (K.wit e) = e))

/-- The local conditions at a dart. -/
def DartOK (q : ℕ) : Prop :=
  K.num q < K.ne ∧ K.num (D.nb K.c q) = K.num q ∧
    (K.dart (K.num q) = q ∨ K.dart (K.num q) = D.nb K.c q) ∧
    min (q % K.per) (D.nb K.c q % K.per) ≤ K.etab (K.num q)

/-- The local conditions at a vertex: its cotree and tree parent edges. -/
def VertexOK (f : ℕ) : Prop :=
  (K.par f = 0 ∨ (K.par f - 1 < K.ne ∧
    ((K.faceL D (K.par f - 1) = f ∧ K.pos (K.faceR D (K.par f - 1)) < K.pos f) ∨
      (K.faceR D (K.par f - 1) = f ∧ K.pos (K.faceL D (K.par f - 1)) < K.pos f)))) ∧
  (K.up f = 0 ∨ (K.up f - 1 < K.ne ∧
    ((K.left D (K.up f - 1) = f ∧ K.depth (K.right D (K.up f - 1)) < K.depth f) ∨
      (K.right D (K.up f - 1) = f ∧ K.depth (K.left D (K.up f - 1)) < K.depth f))))

/-- The condition at a vertex `f` of color `c`: the walk around `f` from its
chosen triangle closes up after `deg f` steps without repetition, and the
signatures of the darts met cancel. This is the cocycle condition: the
signatures vanish on the boundary of the face `f` of the restricted lattice. -/
def StarOK (f : ℕ) : Prop :=
  D.col f ≠ K.c ∨
    (D.lrep f < D.n ∧ D.vtx K.c (D.lrep f) = f ∧ 0 < K.deg f ∧ K.deg f % 2 = 0 ∧
      D.rotEndN K.a K.b (K.deg f) (D.lrep f) = D.lrep f ∧
      (D.rotListN K.a K.b (K.deg f) (D.lrep f)).Nodup ∧
      (D.rotListN K.a K.b (K.deg f) (D.lrep f)).foldr
        (fun q acc => Nat.xor acc (K.sig (K.num q))) 0 = 0)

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
  (K.adj u).flatMap fun p => ((K.adj p.2).filter fun p' => !(Nat.beq p'.1 p.1)).map Prod.snd

/-- The vertex `u`, if it is a left end of edges, lies on no cycle of length
four of the restricted lattice: no vertex is reached from `u` by two different
paths of two edges. -/
def SquareOK (u : ℕ) : Prop := D.col u ≠ K.a ∨ (K.twoStep u).Nodup

/-- The search data of the base dart `q0`: the search only crosses edges of at
least the type of `q0`. -/
def searchData (q0 : ℕ) : SearchData where
  adj := fun v => (K.adj v).filter fun st => Nat.ble (q0 % K.per) (K.etab st.1)
  sig := K.sig
  s := K.left D (K.num q0)
  d0 := K.d0 (K.sclass q0)
  d1 := K.d1 (K.sclass q0)
  pre := K.pre (K.sclass q0)
  step := fun aux e => addComp aux (K.faceL D e) (K.faceR D e)
  ok := fun acc aux => okWalk K.lim K.sys (K.faceL D) (K.faceR D) acc aux || K.okCut D acc aux

/-- The conditions for the base dart `q0`: valid potentials on the edges of at
least its type, and a successful search. -/
def StartOK (q0 : ℕ) : Prop :=
  K.pre (K.sclass q0) (K.left D (K.num q0)) = 0 ∧
    K.d0 (K.sclass q0) (K.left D (K.num q0)) = 0 ∧
    (∀ e < K.ne, K.etab e < q0 % K.per ∨
      (K.StepOK (K.sclass q0) (K.left D e) (K.right D e) (K.sig e) ∧
        K.StepOK (K.sclass q0) (K.right D e) (K.left D e) (K.sig e))) ∧
    (K.searchData D q0).dfs (K.lim - 1) (K.right D (K.num q0)) (K.sig (K.num q0))
      (1 <<< K.right D (K.num q0)) [K.num q0]
      (addComp [] (K.faceL D (K.num q0)) (K.faceR D (K.num q0))) = true

instance (e : ℕ) : Decidable (K.EdgeOK D e) := by
  unfold EdgeOK
  infer_instance

instance (q : ℕ) : Decidable (K.DartOK D q) := by
  unfold DartOK
  infer_instance

instance (f : ℕ) : Decidable (K.VertexOK D f) := by
  unfold VertexOK
  infer_instance

instance (f : ℕ) : Decidable (K.StarOK D f) := by
  unfold StarOK
  infer_instance

instance (q0 u v sg : ℕ) : Decidable (K.StepOK q0 u v sg) := by
  unfold StepOK
  infer_instance

instance (u : ℕ) : Decidable (K.SquareOK D u) := by
  unfold SquareOK
  infer_instance

/-- The certificate is valid, with base darts `q0 < per`. -/
structure Valid (per : ℕ) : Prop where
  hc : K.c < 3
  ha : K.a < 3
  hb : K.b < 3
  hac : K.a ≠ K.c
  hbc : K.b ≠ K.c
  hab : K.a ≠ K.b
  hper : K.per = per
  hsys : K.sys ≤ K.lim + 1
  hlim : K.lim < K.sys + 3 ∨ (K.lim < K.sys + 5 ∧ ∀ u < D.nv, K.SquareOK D u)
  edge : ∀ e < K.ne, K.EdgeOK D e
  dart : ∀ q < D.n, K.DartOK D q
  vertex : ∀ f < D.nv, K.VertexOK D f
  star : ∀ f < D.nv, K.StarOK D f
  start : ∀ q0 < per, q0 % K.per ≤ D.nb K.c q0 % K.per → K.StartOK D q0

/-- The Boolean check of `EdgeOK` on a range of edges. -/
def edgeIn (lo hi : ℕ) : Bool := allIn lo hi fun e => decide (K.EdgeOK D e)

/-- The Boolean check of `DartOK` on a range of triangles. -/
def dartIn (lo hi : ℕ) : Bool := allIn lo hi fun q => decide (K.DartOK D q)

/-- The Boolean check of `VertexOK` on a range of vertices. -/
def vertexIn (lo hi : ℕ) : Bool := allIn lo hi fun f => decide (K.VertexOK D f)

/-- The Boolean check of `StarOK` on a range of vertices. -/
def starIn (lo hi : ℕ) : Bool := allIn lo hi fun f => decide (K.StarOK D f)

/-- The Boolean check of `SquareOK` on a range of vertices. -/
def squareIn (lo hi : ℕ) : Bool := allIn lo hi fun u => decide (K.SquareOK D u)

theorem ok_of_squareIn {lo hi : ℕ} (h : K.squareIn D lo hi = true) :
    ∀ u, lo ≤ u → u < hi → K.SquareOK D u := forall_of_allIn h

theorem ok_of_edgeIn {lo hi : ℕ} (h : K.edgeIn D lo hi = true) :
    ∀ e, lo ≤ e → e < hi → K.EdgeOK D e := forall_of_allIn h

theorem ok_of_dartIn {lo hi : ℕ} (h : K.dartIn D lo hi = true) :
    ∀ q, lo ≤ q → q < hi → K.DartOK D q := forall_of_allIn h

theorem ok_of_vertexIn {lo hi : ℕ} (h : K.vertexIn D lo hi = true) :
    ∀ f, lo ≤ f → f < hi → K.VertexOK D f := forall_of_allIn h

theorem ok_of_starIn {lo hi : ℕ} (h : K.starIn D lo hi = true) :
    ∀ f, lo ≤ f → f < hi → K.StarOK D f := forall_of_allIn h

/-- The Boolean check of the potential conditions of the class `j` on a range
of edges, for the edges of type at least `t`. -/
def stepIn (j t lo hi : ℕ) : Bool :=
  allIn lo hi fun e => decide (K.etab e < t ∨
    (K.StepOK j (K.left D e) (K.right D e) (K.sig e) ∧
      K.StepOK j (K.right D e) (K.left D e) (K.sig e)))

theorem ok_of_stepIn {j t lo hi : ℕ} (h : K.stepIn D j t lo hi = true) :
    ∀ e, lo ≤ e → e < hi → K.etab e < t ∨
      (K.StepOK j (K.left D e) (K.right D e) (K.sig e) ∧
        K.StepOK j (K.right D e) (K.left D e) (K.sig e)) := forall_of_allIn h

/-- The Boolean check of the search from the base dart `q0`, without the
potential conditions on the edges. -/
def searchCheck (q0 : ℕ) : Bool :=
  decide (K.pre (K.sclass q0) (K.left D (K.num q0)) = 0) &&
    decide (K.d0 (K.sclass q0) (K.left D (K.num q0)) = 0) &&
    (K.searchData D q0).dfs (K.lim - 1) (K.right D (K.num q0)) (K.sig (K.num q0))
      (1 <<< K.right D (K.num q0)) [K.num q0]
      (addComp [] (K.faceL D (K.num q0)) (K.faceR D (K.num q0)))

/-- The conditions for a base dart from its search and the potential
conditions of its class on all edges. -/
theorem startOK_of_searchCheck {q0 j t : ℕ} (hj : K.sclass q0 = j) (ht : q0 % K.per = t)
    (h : K.searchCheck D q0 = true)
    (hs : ∀ e < K.ne, K.etab e < t ∨
      (K.StepOK j (K.left D e) (K.right D e) (K.sig e) ∧
        K.StepOK j (K.right D e) (K.left D e) (K.sig e))) : K.StartOK D q0 := by
  subst hj
  subst ht
  simp only [searchCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, hs, h.2⟩

/-- The search from the base dart `q0` below a path of branch choices (see
`SearchData.dfsSub`). -/
def searchSub (q0 : ℕ) (π : List ℕ) : Bool :=
  (K.searchData D q0).dfsSub π (K.lim - 1) (K.right D (K.num q0)) (K.sig (K.num q0))
    (1 <<< K.right D (K.num q0)) [K.num q0]
    (addComp [] (K.faceL D (K.num q0)) (K.faceR D (K.num q0)))

/-- A search below a path succeeds if it succeeds below each of its branches.
This cuts a long search into several kernel checks. -/
theorem searchSub_of_children {dmax : ℕ} (hlen : ∀ v, (K.adj v).length ≤ dmax) {q0 : ℕ}
    {π : List ℕ} (h : ∀ i < dmax, K.searchSub D q0 (π ++ [i]) = true) :
    K.searchSub D q0 π = true :=
  (K.searchData D q0).dfsSub_of_children
    (fun v => (List.length_filter_le _ _).trans (hlen v)) π _ _ _ _ _ _ h

/-- The searches below several branches of a path at once. -/
def searchSubs (q0 : ℕ) (π is : List ℕ) : Bool :=
  is.all fun i => K.searchSub D q0 (π ++ [i])

theorem searchSub_of_searchSubs {q0 : ℕ} {π is : List ℕ}
    (h : K.searchSubs D q0 π is = true) {i : ℕ} (hi : i ∈ is) :
    K.searchSub D q0 (π ++ [i]) = true :=
  List.all_eq_true.1 h i hi

/-- The check of a base dart from the search below the empty path. -/
theorem searchCheck_of_searchSub {q0 : ℕ}
    (hpre : K.pre (K.sclass q0) (K.left D (K.num q0)) = 0)
    (hd0 : K.d0 (K.sclass q0) (K.left D (K.num q0)) = 0)
    (h : K.searchSub D q0 [] = true) : K.searchCheck D q0 = true := by
  simp only [searchCheck, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨hpre, hd0⟩, h⟩

end ColorTables

end Quantum.Stabilizer.ColorSurface
