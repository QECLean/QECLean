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
  /-- The distance potential of the search from a base dart. -/
  d0 : ℕ → ℕ → ℕ
  /-- The second potential of the search from a base dart. -/
  d1 : ℕ → ℕ → ℕ
  /-- The reference signatures of the search from a base dart. -/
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
    (K.dart (K.num q) = q ∨ K.dart (K.num q) = D.nb K.c q)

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
`sg`, for the search from the base dart `q0`. -/
def StepOK (q0 u v sg : ℕ) : Prop :=
  K.d0 q0 u ≤ K.d0 q0 v + 1 ∧
    K.d1 q0 u ≤ (if K.pre q0 u ^^^ sg = K.pre q0 v then K.d1 q0 v else K.d0 q0 v) + 1

/-- The search data of the base dart `q0`. -/
def searchData (q0 : ℕ) : SearchData where
  adj := K.adj
  sig := K.sig
  s := K.left D (K.num q0)
  d0 := K.d0 q0
  d1 := K.d1 q0
  pre := K.pre q0
  step := fun aux e => addComp aux (K.faceL D e) (K.faceR D e)
  ok := okWalk K.lim K.sys (K.faceL D) (K.faceR D)

/-- The conditions for the base dart `q0`: valid potentials and a successful
search. -/
def StartOK (q0 : ℕ) : Prop :=
  K.pre q0 (K.left D (K.num q0)) = 0 ∧ K.d0 q0 (K.left D (K.num q0)) = 0 ∧
    (∀ e < K.ne, K.StepOK q0 (K.left D e) (K.right D e) (K.sig e) ∧
      K.StepOK q0 (K.right D e) (K.left D e) (K.sig e)) ∧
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

/-- The certificate is valid, with base darts `q0 < per`. -/
structure Valid (per : ℕ) : Prop where
  hc : K.c < 3
  ha : K.a < 3
  hb : K.b < 3
  hac : K.a ≠ K.c
  hbc : K.b ≠ K.c
  hab : K.a ≠ K.b
  hsys : K.sys ≤ K.lim + 1
  hlim : K.lim < K.sys + 3
  edge : ∀ e < K.ne, K.EdgeOK D e
  dart : ∀ q < D.n, K.DartOK D q
  vertex : ∀ f < D.nv, K.VertexOK D f
  star : ∀ f < D.nv, K.StarOK D f
  start : ∀ q0 < per, K.StartOK D q0

/-- The Boolean check of the conditions on one base dart. -/
def startCheck (q0 : ℕ) : Bool :=
  decide (K.pre q0 (K.left D (K.num q0)) = 0) && decide (K.d0 q0 (K.left D (K.num q0)) = 0) &&
    allBelow K.ne (fun e => decide (K.StepOK q0 (K.left D e) (K.right D e) (K.sig e) ∧
      K.StepOK q0 (K.right D e) (K.left D e) (K.sig e))) &&
    (K.searchData D q0).dfs (K.lim - 1) (K.right D (K.num q0)) (K.sig (K.num q0))
      (1 <<< K.right D (K.num q0)) [K.num q0]
      (addComp [] (K.faceL D (K.num q0)) (K.faceR D (K.num q0)))

/-- The Boolean check of `EdgeOK` on a range of edges. -/
def edgeIn (lo hi : ℕ) : Bool := allIn lo hi fun e => decide (K.EdgeOK D e)

/-- The Boolean check of `DartOK` on a range of triangles. -/
def dartIn (lo hi : ℕ) : Bool := allIn lo hi fun q => decide (K.DartOK D q)

/-- The Boolean check of `VertexOK` on a range of vertices. -/
def vertexIn (lo hi : ℕ) : Bool := allIn lo hi fun f => decide (K.VertexOK D f)

/-- The Boolean check of `StarOK` on a range of vertices. -/
def starIn (lo hi : ℕ) : Bool := allIn lo hi fun f => decide (K.StarOK D f)

theorem ok_of_edgeIn {lo hi : ℕ} (h : K.edgeIn D lo hi = true) :
    ∀ e, lo ≤ e → e < hi → K.EdgeOK D e := forall_of_allIn h

theorem ok_of_dartIn {lo hi : ℕ} (h : K.dartIn D lo hi = true) :
    ∀ q, lo ≤ q → q < hi → K.DartOK D q := forall_of_allIn h

theorem ok_of_vertexIn {lo hi : ℕ} (h : K.vertexIn D lo hi = true) :
    ∀ f, lo ≤ f → f < hi → K.VertexOK D f := forall_of_allIn h

theorem ok_of_starIn {lo hi : ℕ} (h : K.starIn D lo hi = true) :
    ∀ f, lo ≤ f → f < hi → K.StarOK D f := forall_of_allIn h

theorem startOK_of_startCheck {q0 : ℕ} (h : K.startCheck D q0 = true) : K.StartOK D q0 := by
  simp only [startCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1.1, h.1.1.2, forall_lt_of_allBelow h.1.2, h.2⟩

/-- The Boolean check of the potential conditions of the base dart `q0` on a
range of edges. -/
def stepIn (q0 lo hi : ℕ) : Bool :=
  allIn lo hi fun e => decide (K.StepOK q0 (K.left D e) (K.right D e) (K.sig e) ∧
    K.StepOK q0 (K.right D e) (K.left D e) (K.sig e))

theorem ok_of_stepIn {q0 lo hi : ℕ} (h : K.stepIn D q0 lo hi = true) :
    ∀ e, lo ≤ e → e < hi → K.StepOK q0 (K.left D e) (K.right D e) (K.sig e) ∧
      K.StepOK q0 (K.right D e) (K.left D e) (K.sig e) := forall_of_allIn h

/-- The Boolean check of the search from the base dart `q0`, without the
potential conditions on the edges. -/
def searchCheck (q0 : ℕ) : Bool :=
  decide (K.pre q0 (K.left D (K.num q0)) = 0) && decide (K.d0 q0 (K.left D (K.num q0)) = 0) &&
    (K.searchData D q0).dfs (K.lim - 1) (K.right D (K.num q0)) (K.sig (K.num q0))
      (1 <<< K.right D (K.num q0)) [K.num q0]
      (addComp [] (K.faceL D (K.num q0)) (K.faceR D (K.num q0)))

/-- The conditions for a base dart from the search and the potential
conditions on all edges. -/
theorem startOK_of_searchCheck {q0 : ℕ} (h : K.searchCheck D q0 = true)
    (hs : ∀ e < K.ne, K.StepOK q0 (K.left D e) (K.right D e) (K.sig e) ∧
      K.StepOK q0 (K.right D e) (K.left D e) (K.sig e)) : K.StartOK D q0 := by
  simp only [searchCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, hs, h.2⟩

end ColorTables

end Quantum.Stabilizer.ColorSurface
