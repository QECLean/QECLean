module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorTables

/-!
# Soundness of the per-color table certificate

`ColorTables.lt_chainWeight`: for valid triangulation tables `D`, symmetry
tables `Y` and a color certificate `K`, every zero-syndrome chain of the color
code of `D` whose restriction to the color `K.c` is not a boundary has weight
more than `K.lim`.

The proof instantiates `lt_chainWeight_of_search` on the types `Fin D.n`,
`Fin D.nv`, `Fin K.ne`, with the codes `Fin.val`.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

namespace ColorTables

variable {D : Tables} {K : ColorTables}

/-- A bit of a signature shifted into the block of the face `g`, read in the
block of the face `f`. -/
theorem testBit_shiftLeft_block {s w i : ℕ} (hs : s < 2 ^ w) (hi : i < w) (g f : ℕ) :
    (s <<< (w * g)).testBit (w * f + i) = (decide (g = f) && s.testBit i) := by
  rw [Nat.testBit_shiftLeft]
  rcases lt_trichotomy g f with h | rfl | h
  · have hle : w * g ≤ w * f + i := (Nat.mul_le_mul_left w h.le).trans (Nat.le_add_right _ _)
    have hbig : s.testBit (w * f + i - w * g) = false := by
      refine Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) ?_))
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      have : w * (g + d + 1) = w * g + w * d + w := by ring
      omega
    simp [hle, hbig, h.ne]
  · simp
  · have hlt : ¬ w * g ≤ w * f + i := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt h
      have : w * (f + d + 1) = w * f + w * d + w := by ring
      omega
    simp [hlt, h.ne']

/-- **Soundness of the table certificate.** -/
theorem lt_chainWeight (hD : D.Valid) {Y : SymTables} (hY : Y.Valid D) (hK : K.Valid D Y.per)
    (x : Fin D.n → ZMod 2)
    (hx : x ∈ (Tables.toTriangulation hD).homologicalCode.cycles)
    (hnb : x ∉ (Tables.toTriangulation hD).resBoundaries ⟨K.c, hK.hc⟩) :
    K.lim < (Tables.toTriangulation hD).homologicalCode.chainWeight x := by
  classical
  set T := Tables.toTriangulation hD with hT
  let cF : Fin 3 := ⟨K.c, hK.hc⟩
  let aF : Fin 3 := ⟨K.a, hK.ha⟩
  let bF : Fin 3 := ⟨K.b, hK.hb⟩
  have hac : aF ≠ cF := fun h => hK.hac (congrArg Fin.val h)
  have hbc : bF ≠ cF := fun h => hK.hbc (congrArg Fin.val h)
  have hab : aF ≠ bF := fun h => hK.hab (congrArg Fin.val h)
  let σ : EdgeSection T cF (Fin K.ne) :=
    { num := fun q : Fin D.n => ⟨K.num q, (hK.dart q q.2).1⟩
      dart := fun e => (⟨K.dart e, (hK.edge e e.2).1⟩ : Fin D.n)
      num_dart := fun e => Fin.ext (hK.edge e e.2).2.1
      num_nb := fun q : Fin D.n => Fin.ext (hK.dart q q.2).2.1
      dart_num := fun q : Fin D.n => (hK.dart q q.2).2.2.imp (fun h => Fin.ext h)
        (fun h => Fin.ext h) }
  set S := T.restricted aF bF σ with hS
  have hleft : ∀ e : Fin K.ne, (S.left e : Fin D.nv).val = K.left D e := fun _ => rfl
  have hright : ∀ e : Fin K.ne, (S.right e : Fin D.nv).val = K.right D e := fun _ => rfl
  have hfL : ∀ e : Fin K.ne, (S.faceL e : Fin D.nv).val = K.faceL D e := fun _ => rfl
  have hfR : ∀ e : Fin K.ne, (S.faceR e : Fin D.nv).val = K.faceR D e := fun _ => rfl
  -- no parallel edges: the keys increase
  have hmono : ∀ j i : ℕ, i < j → j < K.ne →
      K.left D i * D.nv + K.right D i < K.left D j * D.nv + K.right D j := by
    intro j
    induction j with
    | zero => intro i hi; omega
    | succ j ih =>
      intro i hi hj
      have hstep := (hK.edge j (by omega)).2.2.1 hj
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
      · exact (ih i h (by omega)).trans hstep
      · exact hstep
  have hpar : ∀ e e' : Fin K.ne, S.left e = S.left e' → S.right e = S.right e' → e = e' := by
    intro e e' h1 h2
    have h1' : K.left D e = K.left D e' := by rw [← hleft, ← hleft, h1]
    have h2' : K.right D e = K.right D e' := by rw [← hright, ← hright, h2]
    by_contra hne
    rcases lt_or_gt_of_ne (fun h => hne (Fin.ext h)) with h | h
    · have := hmono e' e h e'.2
      rw [h1', h2'] at this
      exact lt_irrefl _ this
    · have := hmono e e' h e.2
      rw [h1', h2'] at this
      exact lt_irrefl _ this
  -- the tree–cotree certificate
  let sigA : Fin K.ne → ℕ := fun e => K.sig e
  let parA : Fin D.nv → Option (Fin K.ne) := fun f =>
    if h : K.par f ≠ 0 ∧ K.par f - 1 < K.ne then some ⟨K.par f - 1, h.2⟩ else none
  let upA : Fin D.nv → Option (Fin K.ne) := fun v =>
    if h : K.up v ≠ 0 ∧ K.up v - 1 < K.ne then some ⟨K.up v - 1, h.2⟩ else none
  have hparA : ∀ (f : Fin D.nv) (e : Fin K.ne), parA f = some e →
      K.par f ≠ 0 ∧ e.val = K.par f - 1 := by
    intro f e hfe
    simp only [parA] at hfe
    split_ifs at hfe with h
    exact ⟨h.1, (congrArg Fin.val (Option.some.inj hfe)).symm⟩
  have hupA : ∀ (v : Fin D.nv) (e : Fin K.ne), upA v = some e →
      K.up v ≠ 0 ∧ e.val = K.up v - 1 := by
    intro v e hve
    simp only [upA] at hve
    split_ifs at hve with h
    exact ⟨h.1, (congrArg Fin.val (Option.some.inj hve)).symm⟩
  have hparA' : ∀ (f : Fin D.nv) (e : Fin K.ne), K.par f = e.val + 1 → parA f = some e := by
    intro f e h
    have hcond : K.par f ≠ 0 ∧ K.par f - 1 < K.ne := ⟨by omega, by have := e.2; omega⟩
    simp only [parA, dite_eq_left hcond]
    exact congrArg some (Fin.ext (by simp [h]))
  have hupA' : ∀ (v : Fin D.nv) (e : Fin K.ne), K.up v = e.val + 1 → upA v = some e := by
    intro v e h
    have hcond : K.up v ≠ 0 ∧ K.up v - 1 < K.ne := ⟨by omega, by have := e.2; omega⟩
    simp only [upA, dite_eq_left hcond]
    exact congrArg some (Fin.ext (by simp [h]))
  let C : TreeCotree S sigA :=
    { par := parA
      pos := fun f : Fin D.nv => K.pos f.val
      par_spec := by
        intro (f : Fin D.nv) e hfe
        obtain ⟨h0, he⟩ := hparA f e hfe
        rcases (hK.vertex f f.2).1 with h | ⟨-, h⟩
        · exact absurd h h0
        · rw [← he] at h
          exact h.imp (fun h => ⟨Fin.ext h.1, h.2⟩) (fun h => ⟨Fin.ext h.1, h.2⟩)
      up := upA
      depth := fun v : Fin D.nv => K.depth v.val
      up_spec := by
        intro (v : Fin D.nv) e hve
        obtain ⟨h0, he⟩ := hupA v e hve
        rcases (hK.vertex v v.2).2 with h | ⟨-, h⟩
        · exact absurd h h0
        · rw [← he] at h
          exact h.imp (fun h => ⟨Fin.ext h.1, h.2⟩) (fun h => ⟨Fin.ext h.1, h.2⟩)
      kind := by
        intro e
        rcases (hK.edge e e.2).2.2.2.2.2.2 with ⟨-, hw, hp⟩ | ⟨-, hw, hu, hs⟩ | ⟨-, hs, hlo⟩
        · exact Or.inl ⟨⟨K.wit e, hw⟩, hparA' ⟨K.wit e, hw⟩ e hp⟩
        · exact Or.inr (Or.inl ⟨⟨⟨K.wit e, hw⟩, hupA' ⟨K.wit e, hw⟩ e hu⟩, hs⟩)
        · refine Or.inr (Or.inr ⟨K.wit e, fun e' hco => ?_⟩)
          rcases (hK.edge e' e'.2).2.2.2.2.2.2 with ⟨-, hw', hp'⟩ | ⟨-, -, -, hs'⟩ |
            ⟨-, hs', hlo'⟩
          · exact absurd (hparA' ⟨K.wit e', hw'⟩ e' hp') (hco _)
          · have hne : e' ≠ e := fun h => by
              have h2 : K.sig e = 0 := by rw [← h]; exact hs'
              rw [hs] at h2
              exact absurd h2 (Nat.pos_iff_ne_zero.1 (Nat.two_pow_pos _))
            simp only [sigA, hs', Nat.zero_testBit, Bool.false_eq_true, false_iff]
            exact hne
          · simp only [sigA, hs', Nat.testBit_two_pow, decide_eq_true_eq]
            refine ⟨fun h => Fin.ext ?_, fun h => by rw [h]⟩
            rw [← hlo', ← hlo, h] }
  -- the signatures vanish on the boundaries of faces
  have hface : ∀ (f : Fin D.nv) (i : ℕ), ∑ e : Fin K.ne,
      ((if S.faceL e = f then 1 else 0) + (if S.faceR e = f then 1 else 0)) *
        (if (sigA e).testBit i then 1 else 0 : ZMod 2) = 0 := by
    intro f i
    by_cases hi : i < K.w
    · have hx := testBit_xorBelow hK.hne (fun e =>
        Nat.xor (Nat.shiftLeft (K.sig e) (Nat.mul K.w (K.faceL D e)))
          (Nat.shiftLeft (K.sig e) (Nat.mul K.w (K.faceR D e)))) (K.w * f + i)
      have hz : xorBelow K.ne (fun e =>
        Nat.xor (Nat.shiftLeft (K.sig e) (Nat.mul K.w (K.faceL D e)))
          (Nat.shiftLeft (K.sig e) (Nat.mul K.w (K.faceR D e)))) = 0 := hK.face
      rw [hz, Nat.zero_testBit, ← Fin.sum_univ_eq_sum_range] at hx
      simp only [Bool.false_eq_true, ite_false] at hx
      refine (Finset.sum_congr rfl fun e _ => ?_).trans hx.symm
      have hs := (hK.edge e e.2).2.2.2.2.2.1
      have hb : ∀ a b : Bool, ((if (a ^^ b) then 1 else 0 : ZMod 2)) =
          (if a then 1 else 0) + if b then 1 else 0 := by decide
      change _ = (if (K.sig e <<< (K.w * K.faceL D e) ^^^
        K.sig e <<< (K.w * K.faceR D e)).testBit (K.w * f + i) then 1 else 0 : ZMod 2)
      rw [Nat.testBit_xor, hb, testBit_shiftLeft_block hs hi, testBit_shiftLeft_block hs hi]
      have hL : (S.faceL e = f) ↔ K.faceL D e = f.val :=
        ⟨fun h => by rw [← hfL, h], fun h => Fin.ext h⟩
      have hR : (S.faceR e = f) ↔ K.faceR D e = f.val :=
        ⟨fun h => by rw [← hfR, h], fun h => Fin.ext h⟩
      simp only [hL, hR, sigA]
      by_cases h1 : K.faceL D e = f.val <;> by_cases h2 : K.faceR D e = f.val <;>
        by_cases h3 : (K.sig e).testBit i = true <;> simp [h1, h2, h3]
    · refine Finset.sum_eq_zero fun e _ => ?_
      have hs := (hK.edge e e.2).2.2.2.2.2.1
      have : (sigA e).testBit i = false :=
        Nat.testBit_lt_two_pow (hs.trans_le (Nat.pow_le_pow_right (by decide) (not_lt.1 hi)))
      rw [this]
      simp
  have hsigF : ∀ i t, sigBit sigA i (S.faceBd t) = 0 := by
    intro i t
    rw [sigBit_apply]
    have hterm : ∀ e : Fin K.ne, S.faceBd t e * (if (sigA e).testBit i then 1 else 0 : ZMod 2) =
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
  -- the searches
  have hsearch : ∀ q0 : Fin D.n, q0.val < Y.per → ∃ D' : SearchData,
      Encodes S.toMultigraph D' Fin.val Fin.val (S.left (σ.num q0)) ∧
      (∀ e : Fin K.ne, D'.sig e.val = sigA e) ∧
      D'.dfs (K.lim - 1) (S.right (σ.num q0)).val (sigA (σ.num q0))
        (1 <<< (S.right (σ.num q0)).val) [(σ.num q0).val]
        (D'.step [] (σ.num q0).val) = true ∧
      ∀ (W : List (Fin K.ne × Fin D.nv)) (aux : List ℕ),
        D'.ok ((W.map fun st => st.1.val).reverse) aux = true → WalkOK S K.lim K.sys W := by
    intro q0 hq0
    obtain ⟨hpre, hd0, hstep, hdfs⟩ := hK.start q0 hq0
    refine ⟨K.searchData D q0, ?_, fun _ => rfl, hdfs, fun W aux h =>
      walkOK_of_okWalk S Fin.val Fin.val (fun _ => rfl) (fun _ => rfl) W aux h⟩
    refine ⟨Fin.val_injective, rfl, ?_, hpre, hd0, ?_, ?_⟩
    · rintro e a v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (hK.edge e e.2).2.2.2.1
      · exact (hK.edge e e.2).2.2.2.2.1
    · rintro e a v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (hstep e e.2).1.1
      · exact (hstep e e.2).2.1
    · rintro e a v (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (hstep e e.2).1.2
      · exact (hstep e e.2).2.2
  exact ColorTriangulation.lt_chainWeight_of_search hac hbc hab σ sigA C hsigF hpar
    (fun q : Fin D.n => q.val < Y.per) (fun q => Y.exists_isAut_lt_per hD hY q) Fin.val Fin.val
    hsearch hK.hsys hK.hlim x hx hnb

end ColorTables

end Quantum.Stabilizer.ColorSurface
