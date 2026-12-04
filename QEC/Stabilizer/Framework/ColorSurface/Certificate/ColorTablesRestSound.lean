module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorTablesRest
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Instance

/-!
# Soundness of the per-color certificate with two searches

`ColorTables.lt_chainWeight_rest`: for valid triangulation tables `D`,
symmetry tables `Y` and a color certificate `K` valid in the sense of
`ColorTables.ValidRest`, every zero-syndrome chain of the color code of `D`
whose restriction to the color `K.c` is not a boundary has weight more than
`K.lim`. The proof instantiates `lt_chainWeight_of_search_rest` as
`ColorTables.lt_chainWeight` instantiates `lt_chainWeight_of_search`, with
girth six: the restricted lattice is bipartite and has no cycle of length
four.

`Tables.hasCodeDistance_of_colorSym_rest` is the distance of a table color
code from one such certificate and a symmetry of the colors.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological StabilizerGroup

namespace ColorTables

variable {D : Tables} {K : ColorTables}

/-- **Soundness of the table certificate with two searches.** -/
theorem lt_chainWeight_rest (hD : D.Valid) {Y : SymTables} (hY : Y.Valid D)
    (hK : K.ValidRest D Y.per) (x : Fin D.n → ZMod 2)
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
      dart_num := fun q : Fin D.n => (hK.dart q q.2).2.2.1.imp (fun h => Fin.ext h)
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
        rcases (hK.edge e e.2).2.2.2.2.2 with ⟨-, hw, hp⟩ | ⟨-, hw, hu, hs⟩ | ⟨-, hs, hlo⟩
        · exact Or.inl ⟨⟨K.wit e, hw⟩, hparA' ⟨K.wit e, hw⟩ e hp⟩
        · exact Or.inr (Or.inl ⟨⟨⟨K.wit e, hw⟩, hupA' ⟨K.wit e, hw⟩ e hu⟩, hs⟩)
        · refine Or.inr (Or.inr ⟨K.wit e, fun e' hco => ?_⟩)
          rcases (hK.edge e' e'.2).2.2.2.2.2 with ⟨-, hw', hp'⟩ | ⟨-, -, -, hs'⟩ |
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
  have hstar : ∀ (f : Fin D.nv) (i : ℕ), ∑ q : Fin D.n, (if T.vtx cF q = f then
      (if (K.sig (K.num q)).testBit i then 1 else 0 : ZMod 2) else 0) = 0 := by
    intro f i
    rcases hK.star f f.2 with hcol | ⟨hr, hv, hk, heven, hclose, hnd, hx⟩
    · refine Finset.sum_eq_zero fun q _ => ite_eq_right fun hq => ?_
      refine absurd ?_ hcol
      rw [← hq]
      exact (hD.at q q.2 K.c hK.hc).2.2.2.2.1
    · let r : Fin D.n := ⟨D.lrep f, hr⟩
      have hvr : T.vtx cF r = f := Fin.ext hv
      have hclose' : T.rotEnd aF bF (K.deg f) r = r :=
        Fin.ext ((Tables.val_rotEnd hD aF bF _ r).trans hclose)
      have hnd' : (T.rotList aF bF (K.deg f) r).Nodup :=
        List.Nodup.of_map Fin.val (by rw [Tables.map_val_rotList]; exact hnd)
      have hsum := ColorTriangulation.sum_star_eq_sum_rotList (T := T) hac hbc hab hk heven
        hclose' hnd' (fun q : Fin D.n => (if (K.sig (K.num q)).testBit i then 1 else 0 : ZMod 2))
      refine (Finset.sum_congr rfl fun q _ => by rw [hvr]).trans (hsum.trans ?_)
      have hmap : (T.rotList aF bF (K.deg f) r).map
          (fun q : Fin D.n => (if (K.sig (K.num q)).testBit i then 1 else 0 : ZMod 2)) =
          (D.rotListN K.a K.b (K.deg f) (D.lrep f)).map
            (fun q => (if (K.sig (K.num q)).testBit i then 1 else 0 : ZMod 2)) := by
        rw [← Tables.map_val_rotList hD aF bF (K.deg f) r, List.map_map]
        rfl
      rw [hmap, ← ite_testBit_foldr_xor (fun q => K.sig (K.num q)) i, hx]
      simp
  have hface : ∀ (f : Fin D.nv) (i : ℕ), ∑ e : Fin K.ne,
      ((if S.faceL e = f then 1 else 0) + (if S.faceR e = f then 1 else 0)) *
        (if (sigA e).testBit i then 1 else 0 : ZMod 2) = 0 := by
    intro f i
    refine Eq.trans ?_ ((σ.sum_eq (fun q : Fin D.n => if T.vtx cF q = f then
      (if (K.sig (K.num q)).testBit i then 1 else 0 : ZMod 2) else 0)).symm.trans (hstar f i))
    refine Finset.sum_congr rfl fun e _ => ?_
    have h1 : K.num (K.dart e) = e := (hK.edge e e.2).2.1
    have h2 : K.num (D.nb K.c (K.dart e)) = e :=
      ((hK.dart _ (hK.edge e e.2).1).2.1).trans h1
    have hL : (T.vtx cF (σ.dart e) = f) ↔ (S.faceL e = f) := Iff.rfl
    have hR : (T.vtx cF (T.nb cF (σ.dart e)) = f) ↔ (S.faceR e = f) := Iff.rfl
    change _ = (if T.vtx cF (σ.dart e) = f then
        (if (K.sig (K.num (K.dart e))).testBit i then 1 else 0 : ZMod 2) else 0) +
      (if T.vtx cF (T.nb cF (σ.dart e)) = f then
        (if (K.sig (K.num (D.nb K.c (K.dart e)))).testBit i then 1 else 0 : ZMod 2) else 0)
    rw [h1, h2]
    simp only [hL, hR, sigA]
    split_ifs <;> simp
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
  -- every triangle is on the walk around its vertex of color `c`
  have hrot : ∀ q : Fin D.n, q.val ∈
      D.rotListN K.a K.b (K.deg (D.vtx K.c q)) (D.lrep (D.vtx K.c q)) := by
    intro q
    have hf : D.vtx K.c q < D.nv := (hD.at q q.2 K.c hK.hc).2.2.2.1
    rcases hK.star _ hf with hcol | ⟨hr, hv, hk, heven, hclose, -, -⟩
    · exact absurd (hD.at q q.2 K.c hK.hc).2.2.2.2.1 hcol
    · let r : Fin D.n := ⟨D.lrep (D.vtx K.c q), hr⟩
      have hclose' : T.rotEnd aF bF (K.deg (D.vtx K.c q)) r = r :=
        Fin.ext ((Tables.val_rotEnd hD aF bF _ r).trans hclose)
      have hmem := (ColorTriangulation.mem_rotList_iff (T := T) hac hbc hab hk heven hclose'
        q).2 (Fin.ext hv.symm)
      rw [← Tables.map_val_rotList hD aF bF _ r]
      exact List.mem_map_of_mem hmem
  -- nested cuts, of which enough are closed and odd
  have hcut : ∀ (W : List (Fin K.ne × Fin D.nv)) (aux : List ℕ),
      K.okCutSkip D ((W.map fun st => st.1.val).reverse) aux = true →
      ColorTriangulation.WalkBoundRest σ K.lim K.sys W := by
    intro W aux h
    set acc := (W.map fun st => st.1.val).reverse with hacc
    have hlen : acc.length = W.length := by simp [hacc]
    have hmemacc : ∀ st ∈ W, st.1.val ∈ acc := fun st hst => by
      rw [hacc, List.mem_reverse]
      exact List.mem_map.2 ⟨st, hst, rfl⟩
    -- what `cutOK` says about `W`
    have hcutW : ∀ M, K.cutOK D M acc = true →
        (∀ st ∈ W, Nat.testBit M (K.faceL D st.1 + 1) = Nat.testBit M (K.faceR D st.1 + 1)) ∧
          Odd (W.filter fun st => Nat.testBit M (K.faceL D st.1 + 1)).length := by
      intro M hM
      rw [ColorTables.cutOK, Bool.and_eq_true, List.all_eq_true] at hM
      refine ⟨fun st hst => by simpa using hM.1 _ (hmemacc st hst), ?_⟩
      have hodd : (acc.countP fun e => Nat.testBit M (K.faceL D e + 1)) % 2 = 1 :=
        Nat.eq_of_beq_eq_true hM.2
      have hcount : (acc.countP fun e => Nat.testBit M (K.faceL D e + 1)) =
          (W.filter fun st => Nat.testBit M (K.faceL D st.1 + 1)).length := by
        rw [hacc, List.countP_reverse, List.countP_map, List.countP_eq_length_filter]
        rfl
      rw [← hcount]
      exact Nat.odd_iff.2 hodd
    rw [ColorTables.okCutSkip, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨h1, cmp, -, h⟩ := h
    rw [Bool.and_eq_true] at h
    obtain ⟨-, hch⟩ := h
    obtain ⟨L, m, J, hL0, hL, hJnd, hJ, hk⟩ := K.exists_cuts_of_cutsSkip D _ _ _ hch
    -- the levels counted: those of `J`, and the seed if it is a closed odd cut
    obtain ⟨J', hJ', hcard⟩ : ∃ J' : Finset ℕ,
        (∀ j ∈ J', j ≤ m ∧ K.cutOK D (maskS (L j)) acc = true) ∧
          (K.lim - acc.length) / 2 + 1 ≤ J'.card := by
      cases hc : K.cutOK D (maskS (K.facesOf D cmp acc)) acc with
      | true =>
        rw [hc, Bool.cond_true] at hk
        refine ⟨insert 0 J.toFinset, fun j hj => ?_, ?_⟩
        · rcases Finset.mem_insert.1 hj with rfl | hj
          · exact ⟨Nat.zero_le m, by rw [hL0]; exact hc⟩
          · exact (hJ j (List.mem_toFinset.1 hj)).2
        · have h0 : 0 ∉ J.toFinset := fun h0 => by
            have := (hJ 0 (List.mem_toFinset.1 h0)).1
            omega
          rw [Finset.card_insert_of_notMem h0, List.toFinset_card_of_nodup hJnd]
          omega
      | false =>
        rw [hc, Bool.cond_false] at hk
        refine ⟨J.toFinset, fun j hj => (hJ j (List.mem_toFinset.1 hj)).2, ?_⟩
        rw [List.toFinset_card_of_nodup hJnd]
        exact hk
    refine ⟨hlen ▸ Nat.le_of_ble_eq_true h1, fun x β hx hnd hch' hdis hβ => ?_⟩
    let N : ℕ → Fin D.nv → Bool := fun j f =>
      if j ≤ m then Nat.testBit (maskS (L j)) (f.val + 1) else true
    have hN : ∀ j, j ≤ m → ∀ f : Fin D.nv,
        N j f = Nat.testBit (maskS (L j)) (f.val + 1) := fun j hj f => ite_eq_left hj
    have hN' : ∀ j, ¬ j ≤ m → ∀ f : Fin D.nv, N j f = true := fun j hj f => ite_eq_right hj
    have hbound : W.length + 2 * J'.card ≤ T.homologicalCode.chainWeight x := by
      refine ColorTriangulation.length_add_two_mul_card_le_chainWeight σ hx hnd hch' hdis hβ
        N J' (fun j hj st hst => ?_) (fun j hj => ?_) (fun j f hf => ?_) (fun j q hq => ?_)
        ⟨m + 1, fun f => hN' _ (by omega) f⟩
      · rw [hN j (hJ' j hj).1, hN j (hJ' j hj).1]
        exact (hcutW _ (hJ' j hj).2).1 st hst
      · have hfun : (fun st : Fin K.ne × Fin D.nv => N j (T.vtx cF (σ.dart st.1))) =
            fun st => Nat.testBit (maskS (L j)) (K.faceL D st.1 + 1) :=
          funext fun st => hN j (hJ' j hj).1 _
        exact (congrArg (fun p => Odd (W.filter p).length) hfun).mpr
          (hcutW _ (hJ' j hj).2).2
      · by_cases hj : j + 1 ≤ m
        · rw [hN j (by omega)] at hf
          rw [hN _ hj]
          exact testBit_maskS.2 ((hL j (by omega)).1 _ (testBit_maskS.1 hf))
        · exact hN' _ hj f
      · by_cases hj : j + 1 ≤ m
        · rw [hN j (by omega)] at hq
          rw [hN _ hj]
          have hq' : D.vtx K.c q.val ∈ L j := testBit_maskS.1 hq
          have h5 := (hL j (by omega)).2
          rw [ColorTables.nbrOK, List.all_eq_true] at h5
          exact List.all_eq_true.1 (h5 _ hq') q.val (hrot q)
        · exact hN' _ hj _
    omega
  -- the girth: the restricted lattice is bipartite, without parallel edges or
  -- squares
  have hgirth : ∀ α : Fin K.ne → ZMod 2, S.toMultigraph.bd α = 0 → α ≠ 0 →
      6 ≤ (Finset.univ.filter fun e => α e ≠ 0).card := by
    intro α hα h0
    have h4 : 4 < (Finset.univ.filter fun e => α e ≠ 0).card := by
      refine S.toMultigraph.four_lt_card_support
        (ColorTriangulation.restricted_left_ne_right σ hab) hpar ?_ hα h0
      intro e e₁ e₂ e₃ hl₁ hr₂ hl₃ hr₃
      by_contra hno
      rw [not_or] at hno
      have hl₁' : K.left D e₁ = K.left D e := congrArg Fin.val hl₁
      have hr₂' : K.right D e₂ = K.right D e := congrArg Fin.val hr₂
      have hl₃' : K.left D e₃ = K.left D e₂ := congrArg Fin.val hl₃
      have hr₃' : K.right D e₃ = K.right D e₁ := congrArg Fin.val hr₃
      have hne₃ : e₃ ≠ e₁ := fun h31 =>
        hno.2 (hpar e₂ e (by rw [← hl₃, h31, hl₁]) hr₂)
      have hcol : D.col (K.left D e) = K.a :=
        (hD.at _ (hK.edge e e.2).1 K.a hK.ha).2.2.2.2.1
      have hnd := (hK.square _ (S.left e).2).resolve_left (fun h => h hcol)
      rw [ColorTables.twoStep, List.nodup_flatMap] at hnd
      have hA : (e.val, K.right D e) ∈ K.adj (K.left D e) := (hK.edge e e.2).2.2.2.1
      have hA₁ : (e₁.val, K.right D e₁) ∈ K.adj (K.left D e) :=
        hl₁' ▸ (hK.edge e₁ e₁.2).2.2.2.1
      have hB : (e₂.val, K.left D e₂) ∈ K.adj (K.right D e) :=
        hr₂' ▸ (hK.edge e₂ e₂.2).2.2.2.2.1
      have hB₁ : (e₃.val, K.left D e₂) ∈ K.adj (K.right D e₁) := by
        have := (hK.edge e₃ e₃.2).2.2.2.2.1
        rwa [hl₃', hr₃'] at this
      have hA' : (e.val, K.right D e) ∈ K.adj (S.left e).val := hA
      have hA₁' : (e₁.val, K.right D e₁) ∈ K.adj (S.left e).val := hA₁
      obtain ⟨i, hi, hia⟩ := List.getElem_of_mem hA'
      obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hA₁'
      have hij : i ≠ j := fun hij => by
        subst hij
        exact hno.1 (Fin.ext (congrArg Prod.fst (hjb.symm.trans hia)))
      have hpw := List.pairwise_iff_getElem.1 hnd.2
      have hdis : List.Disjoint
          (((K.adj (K.right D e)).filter fun p' => !(Nat.beq p'.1 e.val)).map Prod.snd)
          (((K.adj (K.right D e₁)).filter fun p' => !(Nat.beq p'.1 e₁.val)).map Prod.snd) := by
        rcases lt_or_gt_of_ne hij with hlt | hlt
        · have := hpw i j hi hj hlt
          rw [hia, hjb] at this
          exact this
        · have := hpw j i hj hi hlt
          rw [hia, hjb] at this
          exact this.symm
      refine hdis (a := K.left D e₂) ?_ ?_
      · exact List.mem_map.2 ⟨(e₂.val, K.left D e₂), List.mem_filter.2 ⟨hB,
          (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.2 fun h =>
            hno.2 (Fin.ext (Nat.eq_of_beq_eq_true h)))⟩, rfl⟩
      · exact List.mem_map.2 ⟨(e₃.val, K.left D e₂), List.mem_filter.2 ⟨hB₁,
          (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.2 fun h =>
            hne₃ (Fin.ext (Nat.eq_of_beq_eq_true h)))⟩, rfl⟩
    obtain ⟨k, hk⟩ := S.toMultigraph.even_card_support
      (ColorTriangulation.restricted_left_ne_right σ hab) hα
    omega
  -- the lists `ballL` are balls of the shrunk lattice
  have hball : ∀ (q0 : Fin D.n) (n f : ℕ), f ∈ K.ballL D n (D.vtx K.c q0.val) →
      ∃ q : Fin D.n, D.vtx K.c q.val = f ∧ T.Ball cF n (T.vtx cF q0) (T.vtx cF q) := by
    intro q0 n
    induction n with
    | zero =>
      intro f hf
      rw [ColorTables.ballL, List.mem_singleton] at hf
      exact ⟨q0, hf.symm, rfl⟩
    | succ n ih =>
      intro f hf
      rw [ColorTables.ballL, List.mem_append, List.mem_flatMap] at hf
      rcases hf with hf | ⟨g, hg, hf⟩
      · obtain ⟨q, hq, hb⟩ := ih f hf
        exact ⟨q, hq, Or.inl hb⟩
      · obtain ⟨q1, hq1, hb⟩ := ih g hg
        rw [ColorTables.nbrs, List.mem_map] at hf
        obtain ⟨q2, hq2, rfl⟩ := hf
        have hgv : g < D.nv := hq1 ▸ (hD.at q1 q1.2 K.c hK.hc).2.2.2.1
        rcases hK.star g hgv with hcol | ⟨hr, hv, hk, heven, hclose, -, -⟩
        · exact absurd (hq1 ▸ (hD.at q1 q1.2 K.c hK.hc).2.2.2.2.1) hcol
        · let r : Fin D.n := ⟨D.lrep g, hr⟩
          have hclose' : T.rotEnd aF bF (K.deg g) r = r :=
            Fin.ext ((Tables.val_rotEnd hD aF bF _ r).trans hclose)
          rw [← Tables.map_val_rotList hD aF bF _ r, List.mem_map] at hq2
          obtain ⟨q2', hq2', rfl⟩ := hq2
          have hvq : T.vtx cF q2' = T.vtx cF q1 :=
            ((ColorTriangulation.mem_rotList_iff (T := T) hac hbc hab hk heven hclose'
              q2').1 hq2').trans (Fin.ext (hv.trans hq1.symm))
          exact ⟨T.nb cF q2', rfl, Or.inr ⟨q2', hvq ▸ hb, rfl⟩⟩
  -- the check of a short closed walk
  have hshortOK : ∀ W : List (Fin K.ne × Fin D.nv),
      K.okShort D ((W.map fun st => st.1.val).reverse) = true →
      ColorTriangulation.ShortOK σ W := by
    intro W h
    set acc := (W.map fun st => st.1.val).reverse with hacc
    have hlen : acc.length = W.length := by simp [hacc]
    rw [ColorTables.okShort, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨heven, e0, he0, h⟩ := h
    rw [hlen] at heven h
    refine ⟨Nat.even_iff.2 (Nat.eq_of_beq_eq_true heven), ?_⟩
    rw [hacc, List.mem_reverse, List.mem_map] at he0
    obtain ⟨st0, -, rfl⟩ := he0
    -- a center `q0` whose ball contains the two sides of every edge
    have hcenter : ∀ q0 : Fin D.n,
        K.sidesIn D (maskS (K.ballL D (W.length / 4) (D.vtx K.c q0.val))) acc = true →
        ColorTriangulation.Clustered σ (W.length / 4) (Multigraph.chainOf W) := by
      intro q0 hs
      refine ⟨q0, fun e he => ?_⟩
      have hmem : e.val ∈ acc := by
        obtain ⟨st, hst, rfl⟩ := List.mem_map.1 (Multigraph.mem_of_chainOf_ne_zero he)
        rw [hacc, List.mem_reverse]
        exact List.mem_map.2 ⟨st, hst, rfl⟩
      rw [ColorTables.sidesIn, List.all_eq_true] at hs
      have h2 := hs _ hmem
      rw [Bool.and_eq_true] at h2
      obtain ⟨q, hq, hb⟩ := hball q0 _ _ (testBit_maskS.1 h2.1)
      obtain ⟨q', hq', hb'⟩ := hball q0 _ _ (testBit_maskS.1 h2.2)
      have hL : T.vtx cF q = T.vtx cF (σ.dart e) := Fin.ext hq
      have hR : T.vtx cF q' = T.vtx cF (T.nb cF (σ.dart e)) := Fin.ext hq'
      exact ⟨hL ▸ hb, hR ▸ hb'⟩
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact hcenter (σ.dart st0.1) h
    · exact hcenter (T.nb cF (σ.dart st0.1)) h
  -- the searches
  let ty : Fin D.n → ℕ := fun q => q.val % Y.per
  have hstart : ∀ q0 : Fin D.n, q0.val < Y.per → ty q0 ≤ ty (T.nb cF q0) →
      Encodes S.toMultigraph (K.searchDataRest D q0) Fin.val Fin.val (S.left (σ.num q0))
        (fun e => ty q0 ≤ ty (σ.dart e) ∧ ty q0 ≤ ty (T.nb cF (σ.dart e))) ∧
      K.searchSubRest D q0 [] = true ∧ K.shortCheck D q0 = true := by
    intro q0 hq0 hq0nb
    obtain ⟨hpre, hd0, hstep, hdfs, hsh⟩ := hK.start q0 hq0 (by rw [hK.hper]; exact hq0nb)
    -- an edge whose two darts have at least the type of `q0` passes the filter
    have hfil : ∀ e : Fin K.ne,
        (ty q0 ≤ ty (σ.dart e) ∧ ty q0 ≤ ty (T.nb cF (σ.dart e))) →
        q0.val % K.per ≤ K.etab e := by
      intro e he
      have h1 := (hK.dart (K.dart e) (hK.edge e e.2).1).2.2.2
      rw [(hK.edge e e.2).2.1, hK.hper] at h1
      rw [hK.hper]
      exact (le_min he.1 he.2).trans h1
    refine ⟨⟨Fin.val_injective, rfl, ?_, hpre, hd0, ?_, ?_⟩, hdfs, hsh⟩
    · rintro e a v he (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact List.mem_filter.2 ⟨(hK.edge e e.2).2.2.2.1, Nat.ble_eq_true_of_le (hfil e he)⟩
      · exact List.mem_filter.2 ⟨(hK.edge e e.2).2.2.2.2.1, Nat.ble_eq_true_of_le (hfil e he)⟩
    · rintro e a v he (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (((hstep e e.2).resolve_left (not_lt.2 (hfil e he)))).1.1
      · exact (((hstep e e.2).resolve_left (not_lt.2 (hfil e he)))).2.1
    · rintro e a v he (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (((hstep e e.2).resolve_left (not_lt.2 (hfil e he)))).1.2
      · exact (((hstep e e.2).resolve_left (not_lt.2 (hfil e he)))).2.2
  refine ColorTriangulation.lt_chainWeight_of_search_rest hac hbc hab σ sigA C hsigF
    (fun q : Fin D.n => q.val < Y.per) ty (fun q => Y.exists_isAut_lt_per hD hY q)
    Fin.val Fin.val (fun (q0 : Fin D.n) hq0 hq0nb => ?_)
    (fun (q0 : Fin D.n) hq0 hq0nb => ?_) hK.hsys hgirth
    (by have := hK.hlim; omega) x hx hnb
  · obtain ⟨henc, hdfs, -⟩ := hstart q0 hq0 hq0nb
    refine ⟨K.searchDataRest D q0, henc, fun _ => rfl, hdfs, fun W aux h => ?_⟩
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ColorTriangulation.walkBoundRest_of_walkOK (a := aF) (b := bF) σ
        (walkOK_of_okWalk S Fin.val Fin.val (fun _ => rfl) (fun _ => rfl) W aux h)
    · exact hcut W aux h
  · obtain ⟨henc, -, hsh⟩ := hstart q0 hq0 hq0nb
    refine ⟨(K.searchDataRest D q0).short (K.num q0) (K.okShort D),
      henc.short _ _, fun e => ?_, hsh, fun W _ h => hshortOK W h⟩
    by_cases he : e = σ.num q0
    · rw [ite_eq_left he]
      exact ite_eq_left (congrArg Fin.val he)
    · rw [ite_eq_right he]
      exact ite_eq_right fun h => he (Fin.ext h)

end ColorTables

namespace Tables

variable {D : Tables}

/-- The lower bound of one color certificate with two searches, for an even
distance. -/
theorem le_chainWeight_of_colorTablesRest (hD : D.Valid) {Y : SymTables} (hY : Y.Valid D)
    {K : ColorTables} (hK : K.ValidRest D Y.per) {d : ℕ} (hd : K.lim + 2 = d) (hde : Even d)
    (x : Fin D.n → ZMod 2) (hx : x ∈ (toTriangulation hD).homologicalCode.cycles)
    (hnb : x ∉ (toTriangulation hD).resBoundaries ⟨K.c, hK.hc⟩) :
    d ≤ (toTriangulation hD).homologicalCode.chainWeight x := by
  have h1 : K.lim < (toTriangulation hD).homologicalCode.chainWeight x :=
    ColorTables.lt_chainWeight_rest hD hY hK x hx hnb
  obtain ⟨k, hk⟩ := (toTriangulation hD).even_chainWeight_of_mem_cycles hx
  obtain ⟨j, hj⟩ := hde
  omega

/-- **The distance of a table color code with a symmetry of the colors, from a
certificate with two searches.** One color certificate excluding every weight
up to `d - 2` and a symmetry of the triangulation that moves its color give
the bound for two colors. -/
theorem hasCodeDistance_of_colorSym_rest (hD : D.Valid) {Y : SymTables} (hY : Y.Valid D)
    {K : ColorTables} (hK : K.ValidRest D Y.per) {S : ColorSymTables} (hS : S.Valid D)
    (hc : S.perm K.c ≠ K.c) {d : ℕ} (hd : K.lim + 2 = d) (hde : Even d) {X Z : List ℕ}
    (hX : X.Nodup) (hXn : ∀ q ∈ X, q < D.n) (hXs : D.synMask X = 0) (hXl : X.length = d)
    (hZ : Z.Nodup) (hZn : ∀ q ∈ Z, q < D.n) (hZs : D.synMask Z = 0)
    (hXZ : (Z.filter (· ∈ X)).length % 2 = 1) :
    HasCodeDistance (toTriangulation hD).stabilizerCode d :=
  hasCodeDistance_of_lower hD (a := ⟨K.c, hK.hc⟩)
    (b := ⟨S.perm K.c, (hS.perm K.c hK.hc).1⟩) (fun h => hc (congrArg Fin.val h).symm)
    (le_chainWeight_of_colorTablesRest hD hY hK hd hde)
    (S.le_chainWeight hD hS hK.hc (le_chainWeight_of_colorTablesRest hD hY hK hd hde))
    hX hXn hXs hXl hZ hZn hZs hXZ

end Tables

end Quantum.Stabilizer.ColorSurface
