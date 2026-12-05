module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Subdivide
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.SearchTables
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorSym
public import QEC.Stabilizer.Framework.ColorSurface.Connected

/-!
# Certificates of a subdivided table triangulation

What is checked on the tables of a base triangulation and holds, by a theorem,
for its subdivision `D.subdivide S`:

* `Tables.subdivision`: its triangulation is the subdivision of that of `D`,
  so that the statements of `ColorSurface/Subdivision.lean` apply:
  `detects_subdivide`, `noDigon_subdivide`, `noPar_subdivide`,
  `gemConnected_subdivide`, `vtxSurjective_subdivide`;
* `Tables.subdivide_vertexOK`: the walk around every vertex closes up
  (`VertexOK`), after `deg` steps around a vertex of `D` and six steps around a
  midpoint;
* `SymTables.subdivide_valid`: the automorphisms, which act on the triangles
  `4 q + i` through `q`;
* `ColorSymTables.subdivide_valid`: a symmetry that permutes the colors.

`Tables.gemConnected_of_rank` and `Tables.vtxSurjective_of_vertexOK` give the
hypotheses of the rank formula for the base triangulation.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

namespace Tables

variable (D : Tables) (S : SideTables)

/-! ## The walk around a vertex -/

/-- The conditions at a vertex `v`: it is the vertex of its chosen triangle,
and the walk around it from that triangle closes up after `deg v` steps, in
both directions. -/
def VertexOK (deg : ℕ → ℕ) (v : ℕ) : Prop :=
  D.lrep v < D.n ∧ D.col v < 3 ∧ D.vtx (D.col v) (D.lrep v) = v ∧ 0 < deg v ∧
    deg v % 2 = 0 ∧ ∀ y < 3, ∀ z < 3, y ≠ D.col v → z ≠ D.col v → y ≠ z →
      D.rotEndN y z (deg v) (D.lrep v) = D.lrep v

instance (deg : ℕ → ℕ) (v : ℕ) : Decidable (D.VertexOK deg v) := by
  unfold VertexOK
  haveI : Decidable (∀ y < 3, ∀ z < 3, y ≠ D.col v → z ≠ D.col v → y ≠ z →
      D.rotEndN y z (deg v) (D.lrep v) = D.lrep v) := inferInstance
  infer_instance

/-- The Boolean check of `VertexOK` on a range of vertices. -/
def vertexIn (deg : ℕ → ℕ) (lo hi : ℕ) : Bool := allIn lo hi fun v => decide (D.VertexOK deg v)

theorem ok_of_vertexIn {deg : ℕ → ℕ} {lo hi : ℕ} (h : D.vertexIn deg lo hi = true) :
    ∀ v, lo ≤ v → v < hi → D.VertexOK deg v := forall_of_allIn h

/-- The number of triangles around a vertex of the subdivision: unchanged at
a vertex of `D`, six at a midpoint. -/
def subDeg (deg : ℕ → ℕ) (v : ℕ) : ℕ := if v < D.nv then deg v else 6

/-- The walk around a vertex of `D` in the subdivision follows the walk in `D`
in the other direction. -/
theorem rot_old (x : ℕ) (hx : x < 3) : ∀ (k y z r : ℕ), y < 3 → z < 3 → x ≠ y → x ≠ z → y ≠ z →
    (D.subdivide S).rotEndN y z k (4 * r + x) = 4 * D.rotEndN z y k r + x := by
  intro k
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro y z r hy hz hxy hxz hyz
    have h3 : 3 - y - x = z := by omega
    calc (D.subdivide S).rotEndN y z (k + 1) (4 * r + x)
        = (D.subdivide S).rotEndN z y k ((D.subdivide S).nb y (4 * r + x)) := rfl
      _ = (D.subdivide S).rotEndN z y k (4 * D.nb z r + x) := by
          rw [sub_nb_corner D S y x r hx hxy, h3]
      _ = 4 * D.rotEndN y z k (D.nb z r) + x := ih z y (D.nb z r) hz hy hxz hxy hyz.symm
      _ = 4 * D.rotEndN z y (k + 1) r + x := rfl

/-- The walk around the midpoint of a side closes up after six steps. -/
theorem rot_mid {x y z d : ℕ} (hy : y < 3) (hz : z < 3) (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) (hx : x < 3) (hxx : D.nb x (D.nb x d) = d) :
    (D.subdivide S).rotEndN y z 6 (4 * d + 3) = 4 * d + 3 := by
  have h1 : 3 - z - y = x := by omega
  have h2 : 3 - y - z = x := by omega
  change (D.subdivide S).nb z ((D.subdivide S).nb y ((D.subdivide S).nb z
    ((D.subdivide S).nb y ((D.subdivide S).nb z ((D.subdivide S).nb y (4 * d + 3)))))) = _
  rw [sub_nb_center D S y d, sub_nb_corner D S z y d hy hyz, h1,
    sub_nb_self D S y (D.nb x d) hy, sub_nb_center D S z (D.nb x d),
    sub_nb_corner D S y z (D.nb x d) hz hyz.symm, h2, hxx, sub_nb_self D S z d hz]

variable {D S}

/-- **The walks around the vertices of a subdivision close up.** -/
theorem subdivide_vertexOK (hD : D.Valid) (hS : S.Valid D) {deg : ℕ → ℕ}
    (h : ∀ v < D.nv, D.VertexOK deg v) :
    ∀ v < (D.subdivide S).nv, (D.subdivide S).VertexOK (D.subDeg deg) v := by
  intro v hv
  rw [subdivide_nv] at hv
  by_cases hold : v < D.nv
  · obtain ⟨hl, hc, hvv, hpos, heven, hrot⟩ := h v hold
    have hdeg : D.subDeg deg v = deg v := ite_eq_left hold
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sub_lrep_old D S v hold, subdivide_n]
      omega
    · rw [sub_col_old D S v hold]
      exact hc
    · rw [sub_col_old D S v hold, sub_lrep_old D S v hold,
        sub_vtx_self D S (D.col v) (D.lrep v) (by omega), hvv]
    · rw [hdeg]
      exact hpos
    · rw [hdeg]
      exact heven
    · intro y hy z hz hyc hzc hyz
      rw [sub_col_old D S v hold] at hyc hzc
      rw [hdeg, sub_lrep_old D S v hold,
        rot_old D S (D.col v) hc (deg v) y z (D.lrep v) hy hz (Ne.symm hyc) (Ne.symm hzc) hyz,
        hrot z hz y hy hzc hyc hyz.symm]
  · obtain ⟨e, rfl⟩ : ∃ e, v = D.nv + e := ⟨v - D.nv, by omega⟩
    have he : e < S.ne := by omega
    obtain ⟨hd, hsc, hnum⟩ := hS.side e he
    have hdeg : D.subDeg deg (D.nv + e) = 6 := ite_eq_right hold
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [sub_lrep_mid, subdivide_n]
      omega
    · rw [sub_col_mid]
      exact hsc
    · rw [sub_col_mid, sub_lrep_mid, sub_vtx_other D S (S.scol e) 3 (S.dart e) (by omega)
        (by omega), hnum]
    · rw [hdeg]
      decide
    · rw [hdeg]
    · intro y hy z hz hyc hzc hyz
      rw [sub_col_mid] at hyc hzc
      rw [hdeg, sub_lrep_mid]
      exact rot_mid D S hy hz (Ne.symm hyc) (Ne.symm hzc) hyz hsc
        (hD.at _ hd _ hsc).2.1

/-! ## The triangulation of the subdivision -/

/-- The index of a triangle of the subdivision inside a triangle of `D`. -/
def cornerIdx : Option (Fin 3) → ℕ
  | none => 3
  | some i => i.val

theorem cornerIdx_lt (o : Option (Fin 3)) : cornerIdx o < 4 := by
  cases o with
  | none => decide
  | some i => exact Nat.lt_succ_of_lt i.2

theorem cornerIdx_ne {o : Option (Fin 3)} {x : Fin 3} (h : o ≠ some x) : cornerIdx o ≠ x.val := by
  cases o with
  | none => exact fun h' => absurd x.2 (by rw [← h']; decide)
  | some i => exact fun h' => h (congrArg some (Fin.ext h'))

/-- The triangles of the subdivision. -/
def triEquiv (n : ℕ) : Fin n × Option (Fin 3) ≃ Fin (4 * n) where
  toFun p := ⟨4 * p.1.val + cornerIdx p.2, by
    have := cornerIdx_lt p.2
    have := p.1.2
    omega⟩
  invFun q' := (⟨q'.val / 4, by have := q'.2; omega⟩,
    if h : q'.val % 4 = 3 then none else some ⟨q'.val % 4, by omega⟩)
  left_inv p := by
    obtain ⟨q, o⟩ := p
    have h1 : (4 * q.val + cornerIdx o) / 4 = q.val := by
      have := cornerIdx_lt o
      omega
    have h2 : (4 * q.val + cornerIdx o) % 4 = cornerIdx o := by
      have := cornerIdx_lt o
      omega
    refine Prod.ext (Fin.ext h1) ?_
    cases o with
    | none => exact dite_eq_left h2
    | some i =>
      have h3 : ¬ (4 * q.val + cornerIdx (some i)) % 4 = 3 := by
        rw [h2]
        exact Nat.ne_of_lt i.2
      exact (dite_eq_right h3).trans (congrArg some (Fin.ext h2))
  right_inv q' := by
    apply Fin.ext
    by_cases h : q'.val % 4 = 3
    · change 4 * (q'.val / 4) + cornerIdx (if h : q'.val % 4 = 3 then none
        else some ⟨q'.val % 4, by omega⟩) = q'.val
      rw [dite_eq_left h]
      change 4 * (q'.val / 4) + 3 = q'.val
      omega
    · change 4 * (q'.val / 4) + cornerIdx (if h : q'.val % 4 = 3 then none
        else some ⟨q'.val % 4, by omega⟩) = q'.val
      rw [dite_eq_right h]
      change 4 * (q'.val / 4) + q'.val % 4 = q'.val
      omega

@[simp] theorem triEquiv_val (n : ℕ) (q : Fin n) (o : Option (Fin 3)) :
    (triEquiv n (q, o)).val = 4 * q.val + cornerIdx o := rfl

/-- **The triangulation of `D.subdivide S` is the subdivision of that of
`D`.** -/
def subdivision (hD : D.Valid) (hS : S.Valid D) (hD' : (D.subdivide S).Valid) :
    ColorTriangulation.Subdivision (toTriangulation hD) (toTriangulation hD') where
  tri := triEquiv D.n
  old := fun v => (⟨v.val, Nat.lt_add_right _ v.2⟩ : Fin (D.nv + S.ne))
  mid := fun x q => (⟨D.nv + S.num x.val q.val,
    Nat.add_lt_add_left (hS.at q.val q.2 x.val x.2).1 _⟩ : Fin (D.nv + S.ne))
  nb_center x q := Fin.ext (sub_nb_center D S x.val q.val)
  nb_corner x y i q hxy hxi hyi := Fin.ext (by
    have h3 : 3 - x.val - i.val = y.val := by
      have := val_add_val_add_val hxy hxi hyi
      omega
    change (D.subdivide S).nb x.val (4 * q.val + i.val) = 4 * D.nb y.val q.val + i.val
    rw [sub_nb_corner D S x.val i.val q.val i.2 (fun h => hxi (Fin.ext h.symm)), h3])
  vtx_corner x q := Fin.ext (sub_vtx_self D S x.val q.val (Nat.lt_succ_of_lt x.2))
  vtx_other x q o ho := Fin.ext
    (sub_vtx_other D S x.val (cornerIdx o) q.val (cornerIdx_lt o) (cornerIdx_ne ho))
  old_injective v w h := by
    have h' := congrArg Fin.val h
    exact Fin.ext h'
  old_ne_mid v x q h := by
    have h' : v.val = D.nv + S.num x.val q.val := congrArg Fin.val h
    have := v.2
    omega
  mid_eq_iff x p q := by
    have key := hS.num_eq_iff hD (c := x.val) x.2 p.2 q.2
    constructor
    · intro h
      have h' : D.nv + S.num x.val p.val = D.nv + S.num x.val q.val := congrArg Fin.val h
      rcases key.1 (by omega) with h1 | h1
      · exact Or.inl (Fin.ext h1)
      · exact Or.inr (Fin.ext h1)
    · intro h
      apply Fin.ext
      change D.nv + S.num x.val p.val = D.nv + S.num x.val q.val
      have : S.num x.val p.val = S.num x.val q.val :=
        key.2 (h.imp (congrArg Fin.val) (congrArg Fin.val))
      omega

/-- The signatures of the subdivision: see
`ColorTriangulation.Subdivision.liftSig`. -/
def subSig (c : ℕ) (ω : ℕ → ℕ) (q' : ℕ) : ℕ :=
  if q' % 4 = 3 ∨ q' % 4 = c then ω (q' / 4) else 0

theorem liftSig_eq (hD : D.Valid) (hS : S.Valid D) (hD' : (D.subdivide S).Valid) (c : Fin 3)
    (ω : ℕ → ℕ) : ((subdivision hD hS hD').liftSig c fun q : Fin D.n => ω q.val) =
      fun q' : Fin (4 * D.n) => subSig c.val ω q'.val := by
  funext q'
  obtain ⟨⟨q, o⟩, rfl⟩ := (subdivision hD hS hD').tri.surjective q'
  have h1 : (4 * q.val + cornerIdx o) / 4 = q.val := by
    have := cornerIdx_lt o
    omega
  have h2 : (4 * q.val + cornerIdx o) % 4 = cornerIdx o := by
    have := cornerIdx_lt o
    omega
  change _ = subSig c.val ω (4 * q.val + cornerIdx o)
  rw [subSig, h1, h2]
  cases o with
  | none =>
    have h3 : cornerIdx (none : Option (Fin 3)) = 3 ∨ cornerIdx (none : Option (Fin 3)) = c.val :=
      Or.inl rfl
    rw [ColorTriangulation.Subdivision.liftSig_center, ite_eq_left h3]
  | some j =>
    rw [ColorTriangulation.Subdivision.liftSig_corner]
    by_cases hj : j = c
    · have h3 : cornerIdx (some j) = 3 ∨ cornerIdx (some j) = c.val :=
        Or.inr (congrArg Fin.val hj)
      rw [ite_eq_left hj, ite_eq_left h3]
    · have hj' : ¬ (cornerIdx (some j) = 3 ∨ cornerIdx (some j) = c.val) := by
        rintro (h | h)
        · exact absurd j.2 (by rw [show j.val = 3 from h]; decide)
        · exact hj (Fin.ext h)
      rw [ite_eq_right hj, ite_eq_right hj']

/-- **Signatures that detect the homology of a color detect it in the
subdivision.** -/
theorem detects_subdivide (hD : D.Valid) (hS : S.Valid D) (hD' : (D.subdivide S).Valid)
    {c : Fin 3} {ω : ℕ → ℕ}
    (h : (toTriangulation hD).Detects c fun q : Fin D.n => ω q.val) :
    (toTriangulation hD').Detects c fun q' : Fin (4 * D.n) => subSig c.val ω q'.val := by
  rw [← liftSig_eq hD hS hD' c ω]
  exact (subdivision hD hS hD').detects h

theorem noDigon_subdivide (hD : D.Valid) (hS : S.Valid D) (hD' : (D.subdivide S).Valid)
    {c : Fin 3} (h : (toTriangulation hD).NoDigon c) : (toTriangulation hD').NoDigon c :=
  (subdivision hD hS hD').noDigon h

theorem noPar_subdivide (hD : D.Valid) (hS : S.Valid D) (hD' : (D.subdivide S).Valid)
    {c : Fin 3} (h : (toTriangulation hD).NoDigon c) : (toTriangulation hD').NoPar c :=
  (subdivision hD hS hD').noPar h

theorem gemConnected_subdivide (hD : D.Valid) (hS : S.Valid D) (hD' : (D.subdivide S).Valid)
    (h : (toTriangulation hD).GemConnected) : (toTriangulation hD').GemConnected :=
  (subdivision hD hS hD').gemConnected h

theorem vtxSurjective_subdivide (hD : D.Valid) (hS : S.Valid D) (hD' : (D.subdivide S).Valid)
    (h : (toTriangulation hD).VtxSurjective) : (toTriangulation hD').VtxSurjective := by
  refine (subdivision hD hS hD').vtxSurjective h fun v' => ?_
  by_cases hv : v'.val < D.nv
  · exact Or.inl ⟨(⟨v'.val, hv⟩ : Fin D.nv), Fin.ext rfl⟩
  · have he : v'.val - D.nv < S.ne := by
      have h2 : v'.val < D.nv + S.ne := v'.2
      omega
    obtain ⟨hd, hsc, hnum⟩ := hS.side _ he
    refine Or.inr ⟨⟨S.scol (v'.val - D.nv), hsc⟩, (⟨S.dart (v'.val - D.nv), hd⟩ : Fin D.n),
      Fin.ext ?_⟩
    change v'.val = D.nv + S.num (S.scol (v'.val - D.nv)) (S.dart (v'.val - D.nv))
    rw [hnum]
    omega

/-! ## Connectivity and the vertices of the base triangulation -/

/-- The neighbor relation of a triangulation is symmetric. -/
theorem gem_symm (T : ColorTriangulation) {p q : T.Q}
    (h : Relation.ReflTransGen (fun x y => ∃ c, y = T.nb c x) p q) :
    Relation.ReflTransGen (fun x y => ∃ c, y = T.nb c x) q p := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail r _ _ hs ih =>
    obtain ⟨c, rfl⟩ := hs
    exact Relation.ReflTransGen.head ⟨c, (T.nb_nb c r).symm⟩ ih

/-- The condition of the connectivity certificate at a triangle. -/
def ConnOK (rk : ℕ → ℕ) (q : ℕ) : Prop :=
  q = 0 ∨ rk (D.nb 0 q) < rk q ∨ rk (D.nb 1 q) < rk q ∨ rk (D.nb 2 q) < rk q

instance (rk : ℕ → ℕ) (q : ℕ) : Decidable (D.ConnOK rk q) := by
  unfold ConnOK
  infer_instance

variable (D) in
/-- The Boolean check of `ConnOK` on a range of triangles. -/
def connIn (rk : ℕ → ℕ) (lo hi : ℕ) : Bool := allIn lo hi fun q => decide (D.ConnOK rk q)

theorem ok_of_connIn {rk : ℕ → ℕ} {lo hi : ℕ} (h : D.connIn rk lo hi = true) :
    ∀ q, lo ≤ q → q < hi → D.ConnOK rk q := forall_of_allIn h

/-- A rank that some neighbor decreases, except at the triangle `0`, shows
that the triangulation is connected. -/
theorem gemConnected_of_rank (hD : D.Valid) {rk : ℕ → ℕ} (h : ∀ q < D.n, D.ConnOK rk q)
    (hn : 0 < D.n) : (toTriangulation hD).GemConnected := by
  have reach : ∀ m (q : Fin D.n), rk q.val = m →
      Relation.ReflTransGen (fun x y => ∃ c, y = (toTriangulation hD).nb c x) q
        (⟨0, hn⟩ : Fin D.n) := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro q hm
      have step : ∀ c : Fin 3, rk (D.nb c.val q.val) < rk q.val →
          Relation.ReflTransGen (fun x y => ∃ c, y = (toTriangulation hD).nb c x) q
            (⟨0, hn⟩ : Fin D.n) := fun c hlt =>
        Relation.ReflTransGen.head ⟨c, rfl⟩
          (ih _ (hm ▸ hlt) ((toTriangulation hD).nb c q) rfl)
      rcases h q.val q.2 with h0 | h0 | h0 | h0
      · have : q = (⟨0, hn⟩ : Fin D.n) := Fin.ext h0
        rw [this]
      · exact step 0 h0
      · exact step 1 h0
      · exact step 2 h0
  intro p q
  exact (reach _ p rfl).trans (gem_symm _ (reach _ q rfl))

/-- Every vertex of a table triangulation is the vertex of its chosen
triangle. -/
theorem vtxSurjective_of_vertexOK (hD : D.Valid) {deg : ℕ → ℕ}
    (h : ∀ v < D.nv, D.VertexOK deg v) : (toTriangulation hD).VtxSurjective := by
  intro v
  obtain ⟨hl, hc, hv, -⟩ := h v.val v.2
  exact ⟨⟨D.col v.val, hc⟩, (⟨D.lrep v.val, hl⟩ : Fin D.n), Fin.ext hv⟩

/-- **The number of logical qubits of a connected table triangulation.** -/
theorem finrank_H1_of_connected (hD : D.Valid) (hn : 0 < D.n)
    (hconn : (toTriangulation hD).GemConnected) (hsurj : (toTriangulation hD).VtxSurjective) :
    Module.finrank (ZMod 2) (toTriangulation hD).homologicalCode.H1 =
      D.n - 2 * (D.nv - 2) := by
  have : Nonempty (toTriangulation hD).Q := ⟨(⟨0, hn⟩ : Fin D.n)⟩
  have key := (toTriangulation hD).finrank_H1_eq_of_connected hconn hsurj
  have hcard : Fintype.card (toTriangulation hD).V = D.nv := Fintype.card_fin D.nv
  rw [hcard] at key
  exact key

end Tables

/-! ## Automorphisms -/

/-- Reduction modulo four times a number. -/
lemma four_mul_add_mod (a p i : ℕ) (hi : i < 4) : (4 * a + i) % (4 * p) = 4 * (a % p) + i := by
  by_cases hp : p = 0
  · subst hp
    simp
  · have h1 := Nat.div_add_mod a p
    have h2 := Nat.mod_lt a (Nat.pos_of_ne_zero hp)
    have h : 4 * a + i = 4 * (a % p) + i + 4 * p * (a / p) := by
      rw [Nat.mul_assoc]
      omega
    rw [h, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]

namespace SymTables

variable (Y : SymTables)

/-- The automorphisms of the subdivision: those of `D`, acting on `4 q + i`
through `q`. The type of a triangle is its number modulo `4 * per`. -/
def subdivide : SymTables where
  aut := fun g q' => 4 * Y.aut g (q' / 4) + q' % 4
  per := 4 * Y.per
  arank := fun q' => Y.arank (q' / 4)

@[simp] theorem subdivide_per : Y.subdivide.per = 4 * Y.per := rfl

theorem sub_aut (g q i : ℕ) (hi : i < 4) : Y.subdivide.aut g (4 * q + i) = 4 * Y.aut g q + i := by
  have h1 : (4 * q + i) % 4 = i := by omega
  have h2 : (4 * q + i) / 4 = q := by omega
  change 4 * Y.aut g ((4 * q + i) / 4) + (4 * q + i) % 4 = _
  rw [h1, h2]

theorem sub_arank (q i : ℕ) (hi : i < 4) : Y.subdivide.arank (4 * q + i) = Y.arank q := by
  have h2 : (4 * q + i) / 4 = q := by omega
  change Y.arank ((4 * q + i) / 4) = _
  rw [h2]

variable {Y} {D : Tables} {S : SideTables}

/-- The conditions on a generator at a triangle of the subdivision. -/
theorem sub_okAt {g q i : ℕ} (hi : i < 4) (h : Y.OKAt D g q) :
    Y.subdivide.OKAt (D.subdivide S) g (4 * q + i) := by
  obtain ⟨hlt, hinv, h0, h1, h2, hty⟩ := h
  have hcomm : ∀ y < 3, Y.aut g (D.nb y q) = D.nb y (Y.aut g q) := by
    intro y hy
    interval_cases y
    · exact h0
    · exact h1
    · exact h2
  have hnb : ∀ x < 3, Y.subdivide.aut g ((D.subdivide S).nb x (4 * q + i)) =
      (D.subdivide S).nb x (Y.subdivide.aut g (4 * q + i)) := by
    intro x hx
    rw [sub_aut Y g q i hi]
    by_cases h3 : i = 3
    · subst h3
      rw [Tables.sub_nb_center, Tables.sub_nb_center, sub_aut Y g q x (by omega)]
    · by_cases hix : i = x
      · subst hix
        rw [Tables.sub_nb_self D S i q hx, Tables.sub_nb_self D S i _ hx,
          sub_aut Y g q 3 (by omega)]
      · rw [Tables.sub_nb_corner D S x i q (by omega) hix,
          Tables.sub_nb_corner D S x i _ (by omega) hix, sub_aut Y g _ i hi,
          hcomm _ (by omega)]
  refine ⟨?_, ?_, hnb 0 (by decide), hnb 1 (by decide), hnb 2 (by decide), ?_⟩
  · rw [sub_aut Y g q i hi, Tables.subdivide_n]
    omega
  · rw [sub_aut Y g q i hi, sub_aut Y g _ i hi, hinv]
  · rw [sub_aut Y g q i hi, subdivide_per, four_mul_add_mod _ _ _ hi,
      four_mul_add_mod _ _ _ hi, hty]

/-- **The automorphisms of a subdivision.** -/
theorem subdivide_valid (hY : Y.Valid D) : Y.subdivide.Valid (D.subdivide S) := by
  intro q' hq'
  rw [Tables.subdivide_n] at hq'
  have hq : q' / 4 < D.n := by omega
  have hmod : q' % 4 < 4 := Nat.mod_lt _ (by decide)
  have hdm : q' = 4 * (q' / 4) + q' % 4 := (Nat.div_add_mod q' 4).symm
  obtain ⟨h0, h1, h2, hr⟩ := hY _ hq
  rw [hdm]
  refine ⟨sub_okAt hmod h0, sub_okAt hmod h1, sub_okAt hmod h2, ?_⟩
  rw [sub_aut Y 0 _ _ hmod, sub_aut Y 1 _ _ hmod, sub_aut Y 2 _ _ hmod,
    sub_arank Y _ _ hmod, sub_arank Y _ _ hmod, sub_arank Y _ _ hmod, sub_arank Y _ _ hmod,
    subdivide_per]
  rcases hr with hr | hr | hr | hr
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl hr)
  · exact Or.inr (Or.inr (Or.inl hr))
  · exact Or.inr (Or.inr (Or.inr hr))

end SymTables

/-! ## Symmetries that permute the colors -/

namespace ColorSymTables

variable (Z : ColorSymTables)

/-- The symmetry of the subdivision: the corner at the vertex of color `i`
goes to the corner at the vertex of color `perm i`. -/
def subdivide : ColorSymTables where
  map := fun q' => 4 * Z.map (q' / 4) + (if q' % 4 = 3 then 3 else Z.perm (q' % 4))
  inv := fun q' => 4 * Z.inv (q' / 4) + (if q' % 4 = 3 then 3 else Z.pinv (q' % 4))
  perm := Z.perm
  pinv := Z.pinv

theorem sub_map_center (q : ℕ) : Z.subdivide.map (4 * q + 3) = 4 * Z.map q + 3 := by
  have h1 : (4 * q + 3) % 4 = 3 := by omega
  have h2 : (4 * q + 3) / 4 = q := by omega
  change 4 * Z.map ((4 * q + 3) / 4) + (if (4 * q + 3) % 4 = 3 then 3 else _) = _
  rw [h1, h2, ite_eq_left rfl]

theorem sub_map_corner (q i : ℕ) (hi : i < 3) :
    Z.subdivide.map (4 * q + i) = 4 * Z.map q + Z.perm i := by
  have h1 : (4 * q + i) % 4 = i := by omega
  have h2 : (4 * q + i) / 4 = q := by omega
  change 4 * Z.map ((4 * q + i) / 4) + (if (4 * q + i) % 4 = 3 then 3
    else Z.perm ((4 * q + i) % 4)) = _
  rw [h1, h2, ite_eq_right (show ¬ i = 3 by omega)]

theorem sub_inv_center (q : ℕ) : Z.subdivide.inv (4 * q + 3) = 4 * Z.inv q + 3 := by
  have h1 : (4 * q + 3) % 4 = 3 := by omega
  have h2 : (4 * q + 3) / 4 = q := by omega
  change 4 * Z.inv ((4 * q + 3) / 4) + (if (4 * q + 3) % 4 = 3 then 3 else _) = _
  rw [h1, h2, ite_eq_left rfl]

theorem sub_inv_corner (q i : ℕ) (hi : i < 3) :
    Z.subdivide.inv (4 * q + i) = 4 * Z.inv q + Z.pinv i := by
  have h1 : (4 * q + i) % 4 = i := by omega
  have h2 : (4 * q + i) / 4 = q := by omega
  change 4 * Z.inv ((4 * q + i) / 4) + (if (4 * q + i) % 4 = 3 then 3
    else Z.pinv ((4 * q + i) % 4)) = _
  rw [h1, h2, ite_eq_right (show ¬ i = 3 by omega)]

variable {Z} {D : Tables} {S : SideTables}

/-- **A symmetry of the colors of a subdivision.** -/
theorem subdivide_valid (hZ : Z.Valid D) : Z.subdivide.Valid (D.subdivide S) := by
  have hp : ∀ c < 3, Z.perm c < 3 := fun c hc => (hZ.perm c hc).1
  have hpi : ∀ c < 3, Z.pinv c < 3 := fun c hc => (hZ.perm c hc).2.1
  have hinj : ∀ u < 3, ∀ w < 3, Z.perm u = Z.perm w → u = w := by
    intro u hu w hw h
    rw [← (hZ.perm u hu).2.2.1, ← (hZ.perm w hw).2.2.1, h]
  refine ⟨hZ.perm, ?_⟩
  intro q' hq'
  rw [Tables.subdivide_n] at hq'
  have hq : q' / 4 < D.n := by omega
  have hmod : q' % 4 < 4 := Nat.mod_lt _ (by decide)
  have hdm : q' = 4 * (q' / 4) + q' % 4 := (Nat.div_add_mod q' 4).symm
  obtain ⟨hm, hi, him, hmi, h0, h1, h2⟩ := hZ.tri _ hq
  have hcomm : ∀ y < 3, Z.map (D.nb y (q' / 4)) = D.nb (Z.perm y) (Z.map (q' / 4)) := by
    intro y hy
    interval_cases y
    · exact h0
    · exact h1
    · exact h2
  generalize q' / 4 = q at hq hm hi him hmi hcomm hdm
  generalize q' % 4 = i at hmod hdm
  subst hdm
  by_cases h3 : i = 3
  · subst h3
    have hnb : ∀ x < 3, Z.subdivide.map ((D.subdivide S).nb x (4 * q + 3)) =
        (D.subdivide S).nb (Z.subdivide.perm x) (Z.subdivide.map (4 * q + 3)) := by
      intro x hx
      rw [Tables.sub_nb_center, sub_map_center, sub_map_corner Z q x hx]
      exact (Tables.sub_nb_center D S (Z.perm x) (Z.map q)).symm
    refine ⟨?_, ?_, ?_, ?_, hnb 0 (by decide), hnb 1 (by decide), hnb 2 (by decide)⟩
    · rw [sub_map_center, Tables.subdivide_n]
      omega
    · rw [sub_inv_center, Tables.subdivide_n]
      omega
    · rw [sub_map_center, sub_inv_center, him]
    · rw [sub_inv_center, sub_map_center, hmi]
  · have hi3 : i < 3 := by omega
    have hnb : ∀ x < 3, Z.subdivide.map ((D.subdivide S).nb x (4 * q + i)) =
        (D.subdivide S).nb (Z.subdivide.perm x) (Z.subdivide.map (4 * q + i)) := by
      intro x hx
      change _ = (D.subdivide S).nb (Z.perm x) _
      rw [sub_map_corner Z q i hi3]
      by_cases hix : i = x
      · subst hix
        rw [Tables.sub_nb_self D S i q hi3, sub_map_center,
          Tables.sub_nb_self D S (Z.perm i) _ (hp i hi3)]
      · have hy : 3 - x - i < 3 := by omega
        have hpx := hp x hx
        have hpi' := hp i hi3
        have hpy := hp _ hy
        have hne1 : Z.perm i ≠ Z.perm x := fun h => hix (hinj i hi3 x hx h)
        have hne2 : Z.perm (3 - x - i) ≠ Z.perm x := fun h => by
          have := hinj _ hy x hx h
          omega
        have hne3 : Z.perm (3 - x - i) ≠ Z.perm i := fun h => by
          have := hinj _ hy i hi3 h
          omega
        have h3' : 3 - Z.perm x - Z.perm i = Z.perm (3 - x - i) := by omega
        rw [Tables.sub_nb_corner D S x i q hi3 hix, sub_map_corner Z _ i hi3,
          Tables.sub_nb_corner D S (Z.perm x) (Z.perm i) _ hpi' hne1, h3', hcomm _ hy]
    refine ⟨?_, ?_, ?_, ?_, hnb 0 (by decide), hnb 1 (by decide), hnb 2 (by decide)⟩
    · rw [sub_map_corner Z q i hi3, Tables.subdivide_n]
      have := hp i hi3
      omega
    · rw [sub_inv_corner Z q i hi3, Tables.subdivide_n]
      have := hpi i hi3
      omega
    · rw [sub_map_corner Z q i hi3, sub_inv_corner Z _ _ (hp i hi3), him,
        (hZ.perm i hi3).2.2.1]
    · rw [sub_inv_corner Z q i hi3, sub_map_corner Z _ _ (hpi i hi3), hmi,
        (hZ.perm i hi3).2.2.2]

end ColorSymTables

end Quantum.Stabilizer.ColorSurface
