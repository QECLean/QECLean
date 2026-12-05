module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Tables
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Detect

/-!
# The homology certificate of one color, as tables

`HomTables` holds, for one color `c` of a table triangulation, a numbering of
the edges of the restricted lattice, signatures on them, and a tree–cotree
certificate (`TreeCotree`). `HomTables.detects` is the result: the signatures
detect the homology of the restricted lattice (`ColorTriangulation.Detects`).

Only a triangle-group tiling itself carries such tables. For its
subdivisions the statement follows from `Tables.detects_subdivide`, so the
size of this certificate does not grow with the side of the code.

The condition that the signatures vanish on the boundary of every face is
checked face by face (`StarOK`): the walk around the vertex lists its
triangles, and the signatures of their edges must cancel.

`HomTables.noPar` shows that the restricted lattice has no parallel edges when
the edges are numbered in the order of their pairs of ends (`KeyOK`). A
subdivision needs no such check (`Tables.noPar_subdivide`).
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

/-- The homology certificate for one color, on natural-number codes. -/
structure HomTables where
  /-- The color whose restricted lattice is described. -/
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

namespace HomTables

variable (D : Tables) (H : HomTables)

/-- The left end of an edge. -/
def left (e : ℕ) : ℕ := D.vtx H.a (H.dart e)

/-- The right end of an edge. -/
def right (e : ℕ) : ℕ := D.vtx H.b (H.dart e)

/-- The face on the side of the chosen dart. -/
def faceL (e : ℕ) : ℕ := D.vtx H.c (H.dart e)

/-- The face on the other side. -/
def faceR (e : ℕ) : ℕ := D.vtx H.c (D.nb H.c (H.dart e))

/-- The signature of the edge of a triangle. -/
def dsig (q : ℕ) : ℕ := H.sig (H.num q)

/-- The local conditions at an edge. -/
def EdgeOK (e : ℕ) : Prop :=
  H.dart e < D.n ∧ H.num (H.dart e) = e ∧
    ((H.kind e = 0 ∧ H.wit e < D.nv ∧ H.par (H.wit e) = e + 1) ∨
      (H.kind e = 1 ∧ H.wit e < D.nv ∧ H.up (H.wit e) = e + 1 ∧ H.sig e = 0) ∨
      (H.kind e = 2 ∧ H.sig e = 2 ^ H.wit e ∧ H.loEdge (H.wit e) = e))

/-- The edges are numbered in the order of their pairs of ends. -/
def KeyOK (e : ℕ) : Prop :=
  e + 1 < H.ne → H.left D e * D.nv + H.right D e <
    H.left D (e + 1) * D.nv + H.right D (e + 1)

/-- The local conditions at a dart. -/
def DartOK (q : ℕ) : Prop :=
  H.num q < H.ne ∧ H.num (D.nb H.c q) = H.num q ∧
    (H.dart (H.num q) = q ∨ H.dart (H.num q) = D.nb H.c q)

/-- The local conditions at a vertex: its cotree and tree parent edges. -/
def TreeOK (f : ℕ) : Prop :=
  (H.par f = 0 ∨ (H.par f - 1 < H.ne ∧
    ((H.faceL D (H.par f - 1) = f ∧ H.pos (H.faceR D (H.par f - 1)) < H.pos f) ∨
      (H.faceR D (H.par f - 1) = f ∧ H.pos (H.faceL D (H.par f - 1)) < H.pos f)))) ∧
  (H.up f = 0 ∨ (H.up f - 1 < H.ne ∧
    ((H.left D (H.up f - 1) = f ∧ H.depth (H.right D (H.up f - 1)) < H.depth f) ∨
      (H.right D (H.up f - 1) = f ∧ H.depth (H.left D (H.up f - 1)) < H.depth f))))

/-- The condition at a vertex `f` of color `c`: the walk around `f` from its
chosen triangle closes up after `deg f` steps without repetition, and the
signatures of the darts met cancel. This is the cocycle condition: the
signatures vanish on the boundary of the face `f` of the restricted lattice. -/
def StarOK (f : ℕ) : Prop :=
  D.col f ≠ H.c ∨
    (D.lrep f < D.n ∧ D.vtx H.c (D.lrep f) = f ∧ 0 < H.deg f ∧ H.deg f % 2 = 0 ∧
      D.rotEndN H.a H.b (H.deg f) (D.lrep f) = D.lrep f ∧
      (D.rotListN H.a H.b (H.deg f) (D.lrep f)).Nodup ∧
      (D.rotListN H.a H.b (H.deg f) (D.lrep f)).foldr
        (fun q acc => Nat.xor acc (H.sig (H.num q))) 0 = 0)

instance (e : ℕ) : Decidable (H.EdgeOK D e) := by
  unfold EdgeOK
  infer_instance

instance (e : ℕ) : Decidable (H.KeyOK D e) := by
  unfold KeyOK
  infer_instance

instance (q : ℕ) : Decidable (H.DartOK D q) := by
  unfold DartOK
  infer_instance

instance (f : ℕ) : Decidable (H.TreeOK D f) := by
  unfold TreeOK
  infer_instance

instance (f : ℕ) : Decidable (H.StarOK D f) := by
  unfold StarOK
  infer_instance

/-- The certificate is valid. -/
structure Valid : Prop where
  hc : H.c < 3
  ha : H.a < 3
  hb : H.b < 3
  hac : H.a ≠ H.c
  hbc : H.b ≠ H.c
  hab : H.a ≠ H.b
  edge : ∀ e < H.ne, H.EdgeOK D e
  dart : ∀ q < D.n, H.DartOK D q
  tree : ∀ f < D.nv, H.TreeOK D f
  star : ∀ f < D.nv, H.StarOK D f

/-- The Boolean check of `EdgeOK` on a range of edges. -/
def edgeIn (lo hi : ℕ) : Bool := allIn lo hi fun e => decide (H.EdgeOK D e)

/-- The Boolean check of `KeyOK` on a range of edges. -/
def keyIn (lo hi : ℕ) : Bool := allIn lo hi fun e => decide (H.KeyOK D e)

/-- The Boolean check of `DartOK` on a range of triangles. -/
def dartIn (lo hi : ℕ) : Bool := allIn lo hi fun q => decide (H.DartOK D q)

/-- The Boolean check of `TreeOK` on a range of vertices. -/
def treeIn (lo hi : ℕ) : Bool := allIn lo hi fun f => decide (H.TreeOK D f)

/-- The Boolean check of `StarOK` on a range of vertices. -/
def starIn (lo hi : ℕ) : Bool := allIn lo hi fun f => decide (H.StarOK D f)

theorem ok_of_edgeIn {lo hi : ℕ} (h : H.edgeIn D lo hi = true) :
    ∀ e, lo ≤ e → e < hi → H.EdgeOK D e := forall_of_allIn h

theorem ok_of_keyIn {lo hi : ℕ} (h : H.keyIn D lo hi = true) :
    ∀ e, lo ≤ e → e < hi → H.KeyOK D e := forall_of_allIn h

theorem ok_of_dartIn {lo hi : ℕ} (h : H.dartIn D lo hi = true) :
    ∀ q, lo ≤ q → q < hi → H.DartOK D q := forall_of_allIn h

theorem ok_of_treeIn {lo hi : ℕ} (h : H.treeIn D lo hi = true) :
    ∀ f, lo ≤ f → f < hi → H.TreeOK D f := forall_of_allIn h

theorem ok_of_starIn {lo hi : ℕ} (h : H.starIn D lo hi = true) :
    ∀ f, lo ≤ f → f < hi → H.StarOK D f := forall_of_allIn h

variable {D H}

/-- The two triangles of an edge have the same signature. -/
theorem dsig_nb (hH : H.Valid D) {q : ℕ} (hq : q < D.n) :
    H.dsig (D.nb H.c q) = H.dsig q :=
  congrArg H.sig (hH.dart q hq).2.1

/-- **The signatures of a valid certificate detect the homology of the
restricted lattice.** -/
theorem detects (hD : D.Valid) (hH : H.Valid D) :
    (Tables.toTriangulation hD).Detects ⟨H.c, hH.hc⟩ fun q : Fin D.n => H.dsig q.val := by
  classical
  set T := Tables.toTriangulation hD with hT
  let cF : Fin 3 := ⟨H.c, hH.hc⟩
  let aF : Fin 3 := ⟨H.a, hH.ha⟩
  let bF : Fin 3 := ⟨H.b, hH.hb⟩
  have hac : aF ≠ cF := fun h => hH.hac (congrArg Fin.val h)
  have hbc : bF ≠ cF := fun h => hH.hbc (congrArg Fin.val h)
  have hab : aF ≠ bF := fun h => hH.hab (congrArg Fin.val h)
  let σ : EdgeSection T cF (Fin H.ne) :=
    { num := fun q : Fin D.n => ⟨H.num q, (hH.dart q q.2).1⟩
      dart := fun e => (⟨H.dart e, (hH.edge e e.2).1⟩ : Fin D.n)
      num_dart := fun e => Fin.ext (hH.edge e e.2).2.1
      num_nb := fun q : Fin D.n => Fin.ext (hH.dart q q.2).2.1
      dart_num := fun q : Fin D.n => (hH.dart q q.2).2.2.imp (fun h => Fin.ext h)
        (fun h => Fin.ext h) }
  set S := T.restricted aF bF σ with hS
  -- the tree–cotree certificate
  let sigA : Fin H.ne → ℕ := fun e => H.sig e
  let parA : Fin D.nv → Option (Fin H.ne) := fun f =>
    if h : H.par f ≠ 0 ∧ H.par f - 1 < H.ne then some ⟨H.par f - 1, h.2⟩ else none
  let upA : Fin D.nv → Option (Fin H.ne) := fun v =>
    if h : H.up v ≠ 0 ∧ H.up v - 1 < H.ne then some ⟨H.up v - 1, h.2⟩ else none
  have hparA : ∀ (f : Fin D.nv) (e : Fin H.ne), parA f = some e →
      H.par f ≠ 0 ∧ e.val = H.par f - 1 := by
    intro f e hfe
    simp only [parA] at hfe
    split_ifs at hfe with h
    exact ⟨h.1, (congrArg Fin.val (Option.some.inj hfe)).symm⟩
  have hupA : ∀ (v : Fin D.nv) (e : Fin H.ne), upA v = some e →
      H.up v ≠ 0 ∧ e.val = H.up v - 1 := by
    intro v e hve
    simp only [upA] at hve
    split_ifs at hve with h
    exact ⟨h.1, (congrArg Fin.val (Option.some.inj hve)).symm⟩
  have hparA' : ∀ (f : Fin D.nv) (e : Fin H.ne), H.par f = e.val + 1 → parA f = some e := by
    intro f e h
    have hcond : H.par f ≠ 0 ∧ H.par f - 1 < H.ne := ⟨by omega, by have := e.2; omega⟩
    simp only [parA, dite_eq_left hcond]
    exact congrArg some (Fin.ext (by simp [h]))
  have hupA' : ∀ (v : Fin D.nv) (e : Fin H.ne), H.up v = e.val + 1 → upA v = some e := by
    intro v e h
    have hcond : H.up v ≠ 0 ∧ H.up v - 1 < H.ne := ⟨by omega, by have := e.2; omega⟩
    simp only [upA, dite_eq_left hcond]
    exact congrArg some (Fin.ext (by simp [h]))
  let C : TreeCotree S sigA :=
    { par := parA
      pos := fun f : Fin D.nv => H.pos f.val
      par_spec := by
        intro (f : Fin D.nv) e hfe
        obtain ⟨h0, he⟩ := hparA f e hfe
        rcases (hH.tree f f.2).1 with h | ⟨-, h⟩
        · exact absurd h h0
        · rw [← he] at h
          exact h.imp (fun h => ⟨Fin.ext h.1, h.2⟩) (fun h => ⟨Fin.ext h.1, h.2⟩)
      up := upA
      depth := fun v : Fin D.nv => H.depth v.val
      up_spec := by
        intro (v : Fin D.nv) e hve
        obtain ⟨h0, he⟩ := hupA v e hve
        rcases (hH.tree v v.2).2 with h | ⟨-, h⟩
        · exact absurd h h0
        · rw [← he] at h
          exact h.imp (fun h => ⟨Fin.ext h.1, h.2⟩) (fun h => ⟨Fin.ext h.1, h.2⟩)
      kind := by
        intro e
        rcases (hH.edge e e.2).2.2 with ⟨-, hw, hp⟩ | ⟨-, hw, hu, hs⟩ | ⟨-, hs, hlo⟩
        · exact Or.inl ⟨⟨H.wit e, hw⟩, hparA' ⟨H.wit e, hw⟩ e hp⟩
        · exact Or.inr (Or.inl ⟨⟨⟨H.wit e, hw⟩, hupA' ⟨H.wit e, hw⟩ e hu⟩, hs⟩)
        · refine Or.inr (Or.inr ⟨H.wit e, fun e' hco => ?_⟩)
          rcases (hH.edge e' e'.2).2.2 with ⟨-, hw', hp'⟩ | ⟨-, -, -, hs'⟩ |
            ⟨-, hs', hlo'⟩
          · exact absurd (hparA' ⟨H.wit e', hw'⟩ e' hp') (hco _)
          · have hne : e' ≠ e := fun h => by
              have h2 : H.sig e = 0 := by rw [← h]; exact hs'
              rw [hs] at h2
              exact absurd h2 (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos _))
            simp only [sigA, hs', Nat.zero_testBit, Bool.false_eq_true, false_iff]
            exact hne
          · simp only [sigA, hs', Nat.testBit_two_pow, decide_eq_true_eq]
            refine ⟨fun h => Fin.ext ?_, fun h => by rw [h]⟩
            rw [← hlo', ← hlo, h] }
  -- the signatures vanish on the boundaries of faces
  have hstar : ∀ (f : Fin D.nv) (i : ℕ), ∑ q : Fin D.n, (if T.vtx cF q = f then
      (if (H.sig (H.num q)).testBit i then 1 else 0 : ZMod 2) else 0) = 0 := by
    intro f i
    rcases hH.star f f.2 with hcol | ⟨hr, hv, hk, heven, hclose, hnd, hx⟩
    · refine Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => ?_
      refine absurd ?_ hcol
      rw [← hq]
      exact (hD.at q q.2 H.c hH.hc).2.2.2.2.1
    · let r : Fin D.n := ⟨D.lrep f, hr⟩
      have hvr : T.vtx cF r = f := Fin.ext hv
      have hclose' : T.rotEnd aF bF (H.deg f) r = r :=
        Fin.ext ((Tables.val_rotEnd hD aF bF _ r).trans hclose)
      have hnd' : (T.rotList aF bF (H.deg f) r).Nodup :=
        List.Nodup.of_map Fin.val (by rw [Tables.map_val_rotList]; exact hnd)
      have hsum := ColorTriangulation.sum_star_eq_sum_rotList (T := T) hac hbc hab hk heven
        hclose' hnd' (fun q : Fin D.n => (if (H.sig (H.num q)).testBit i then 1 else 0 : ZMod 2))
      refine (Finset.sum_congr rfl fun q _ => by rw [hvr]).trans (hsum.trans ?_)
      have hmap : (T.rotList aF bF (H.deg f) r).map
          (fun q : Fin D.n => (if (H.sig (H.num q)).testBit i then 1 else 0 : ZMod 2)) =
          (D.rotListN H.a H.b (H.deg f) (D.lrep f)).map
            (fun q => (if (H.sig (H.num q)).testBit i then 1 else 0 : ZMod 2)) := by
        rw [← Tables.map_val_rotList hD aF bF (H.deg f) r, List.map_map]
        rfl
      rw [hmap, ← ite_testBit_foldr_xor (fun q => H.sig (H.num q)) i, hx]
      simp
  have hface : ∀ (f : Fin D.nv) (i : ℕ), ∑ e : Fin H.ne,
      ((if S.faceL e = f then 1 else 0) + (if S.faceR e = f then 1 else 0)) *
        (if (sigA e).testBit i then 1 else 0 : ZMod 2) = 0 := by
    intro f i
    refine Eq.trans ?_ ((σ.sum_eq (fun q : Fin D.n => if T.vtx cF q = f then
      (if (H.sig (H.num q)).testBit i then 1 else 0 : ZMod 2) else 0)).symm.trans (hstar f i))
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : H.num (H.dart e) = e := (hH.edge e e.2).2.1
    have h2 : H.num (D.nb H.c (H.dart e)) = e :=
      ((hH.dart _ (hH.edge e e.2).1).2.1).trans h1
    have hL : (T.vtx cF (σ.dart e) = f) ↔ (S.faceL e = f) := Iff.rfl
    have hR : (T.vtx cF (T.nb cF (σ.dart e)) = f) ↔ (S.faceR e = f) := Iff.rfl
    change _ = (if T.vtx cF (σ.dart e) = f then
        (if (H.sig (H.num (H.dart e))).testBit i then 1 else 0 : ZMod 2) else 0) +
      (if T.vtx cF (T.nb cF (σ.dart e)) = f then
        (if (H.sig (H.num (D.nb H.c (H.dart e)))).testBit i then 1 else 0 : ZMod 2) else 0)
    rw [h1, h2]
    simp only [hL, hR, sigA]
    split_ifs <;> simp
  have hsigF : ∀ i t, sigBit sigA i (S.faceBd t) = 0 := by
    intro i t
    rw [sigBit_apply]
    have hterm : ∀ e : Fin H.ne, S.faceBd t e * (if (sigA e).testBit i then 1 else 0 : ZMod 2) =
        ∑ f, t f * (((if S.faceL e = f then 1 else 0) + (if S.faceR e = f then 1 else 0)) *
          (if (sigA e).testBit i then 1 else 0 : ZMod 2)) := by
      intro e
      rw [SurfaceGraph.faceBd_apply,
        show t (S.faceL e) = ∑ f, t f * (if S.faceL e = f then 1 else 0) by simp,
        show t (S.faceR e) = ∑ f, t f * (if S.faceR e = f then 1 else 0) by simp,
        ← Finset.sum_add_distrib, Finset.sum_mul]
      exact Finset.sum_congr rfl fun f _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f _ => ?_
    rw [← Finset.mul_sum, hface f i, mul_zero]
  exact ColorTriangulation.detects_of_treeCotree hac hbc hab σ sigA C hsigF

/-- **No parallel edges**, when the edges are numbered in the order of their
pairs of ends. -/
theorem noPar (hD : D.Valid) (hH : H.Valid D) (hkey : ∀ e < H.ne, H.KeyOK D e) :
    (Tables.toTriangulation hD).NoPar ⟨H.c, hH.hc⟩ := by
  have hmono : ∀ j i : ℕ, i < j → j < H.ne →
      H.left D i * D.nv + H.right D i < H.left D j * D.nv + H.right D j := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi hj
      have hstep := hkey j (by omega) hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact (ih i h (by omega)).trans hstep
      · exact hstep
  -- the ends of the edge of a dart
  have hl : ∀ q < D.n, H.left D (H.num q) = D.vtx H.a q := by
    intro q hq
    change D.vtx H.a (H.dart (H.num q)) = _
    rcases (hH.dart q hq).2.2 with h | h
    · rw [h]
    · rw [h]
      exact (hD.at q hq H.c hH.hc).2.2.2.2.2.1 H.a hH.ha hH.hac
  have hr : ∀ q < D.n, H.right D (H.num q) = D.vtx H.b q := by
    intro q hq
    change D.vtx H.b (H.dart (H.num q)) = _
    rcases (hH.dart q hq).2.2 with h | h
    · rw [h]
    · rw [h]
      exact (hD.at q hq H.c hH.hc).2.2.2.2.2.1 H.b hH.hb hH.hbc
  have core : ∀ p q : ℕ, p < D.n → q < D.n → D.vtx H.a p = D.vtx H.a q →
      D.vtx H.b p = D.vtx H.b q → p = q ∨ p = D.nb H.c q := by
    intro p q hp hq h1 h2
    have he : H.num p = H.num q := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with h | h
      · have h3 := hmono _ _ h (hH.dart q hq).1
        rw [hl p hp, hl q hq, hr p hp, hr q hq, h1, h2] at h3
        exact lt_irrefl _ h3
      · have h3 := hmono _ _ h (hH.dart p hp).1
        rw [hl p hp, hl q hq, hr p hp, hr q hq, h1, h2] at h3
        exact lt_irrefl _ h3
    have hpp : D.nb H.c (D.nb H.c p) = p := (hD.at p hp H.c hH.hc).2.1
    have hqq : D.nb H.c (D.nb H.c q) = q := (hD.at q hq H.c hH.hc).2.1
    rcases (hH.dart p hp).2.2 with h3 | h3
    · rcases (hH.dart q hq).2.2 with h4 | h4
      · exact Or.inl (h3.symm.trans ((congrArg H.dart he).trans h4))
      · exact Or.inr (h3.symm.trans ((congrArg H.dart he).trans h4))
    · have h5 : D.nb H.c p = H.dart (H.num q) := h3.symm.trans (congrArg H.dart he)
      rcases (hH.dart q hq).2.2 with h4 | h4
      · refine Or.inr ?_
        rw [← hpp, h5, h4]
      · refine Or.inl ?_
        rw [← hpp, h5, h4, hqq]
  intro a' b' ha' hb' hab' p q h1 h2
  have h1' : D.vtx a'.val p.val = D.vtx a'.val q.val := congrArg Fin.val h1
  have h2' : D.vtx b'.val p.val = D.vtx b'.val q.val := congrArg Fin.val h2
  have ha'' : a'.val ≠ H.c := fun h => ha' (Fin.ext h)
  have hb'' : b'.val ≠ H.c := fun h => hb' (Fin.ext h)
  have hab'' : a'.val ≠ b'.val := fun h => hab' (Fin.ext h)
  have hres : p.val = q.val ∨ p.val = D.nb H.c q.val := by
    have hcase : (a'.val = H.a ∧ b'.val = H.b) ∨ (a'.val = H.b ∧ b'.val = H.a) := by
      have h3 := a'.2
      have h4 := b'.2
      have h5 := hH.ha
      have h6 := hH.hb
      have h7 := hH.hc
      have h8 := hH.hac
      have h9 := hH.hbc
      have h10 := hH.hab
      omega
    rcases hcase with ⟨e1, e2⟩ | ⟨e1, e2⟩
    · rw [e1] at h1'
      rw [e2] at h2'
      exact core _ _ p.2 q.2 h1' h2'
    · rw [e1] at h1'
      rw [e2] at h2'
      exact core _ _ p.2 q.2 h2' h1'
  exact hres.imp (fun h => Fin.ext h) (fun h => Fin.ext h)

end HomTables

end Quantum.Stabilizer.ColorSurface
