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
  -- nested odd cuts
  have hcut : ∀ (W : List (Fin K.ne × Fin D.nv)) (aux : List ℕ),
      K.okCut D ((W.map fun st => st.1.val).reverse) aux = true →
      ColorTriangulation.WalkBound σ K.lim K.sys W := by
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
    rw [ColorTables.okCut, Bool.and_eq_true, List.any_eq_true] at h
    obtain ⟨h1, cmp, -, h⟩ := h
    rw [Bool.and_eq_true, Bool.and_eq_true] at h
    obtain ⟨⟨-, hc0⟩, hch⟩ := h
    obtain ⟨L, hL0, hL⟩ := K.exists_cuts_of_cutsFrom D _ _ hch
    set r := (K.lim - acc.length) / 2 with hr
    have hLcut : ∀ j < r + 1, K.cutOK D (maskOf (L j)) acc = true := by
      intro j hj
      cases j with
      | zero => rw [hL0]; exact hc0
      | succ j => exact (hL j (by omega)).1
    refine ⟨hlen ▸ Nat.le_of_ble_eq_true h1, 2 * (r + 1), by omega, fun x hx hnd hW => ?_⟩
    let N : ℕ → Fin D.nv → Bool := fun j f => Nat.testBit (maskOf (L j)) (f.val + 1)
    refine ColorTriangulation.two_mul_le_fullWeight_of_cuts σ hx hnd hW (r + 1) N
      (fun j hj st hst => (hcutW _ (hLcut j hj)).1 st hst)
      (fun j hj => (hcutW _ (hLcut j hj)).2)
      (fun j hj f hf => testBit_maskOf.2 ((hL j (by omega)).2.1 _ (testBit_maskOf.1 hf)))
      (fun j hj q hq => ?_)
    have hq' : D.vtx K.c q.val ∈ L j := testBit_maskOf.1 hq
    have h5 := (hL j (by omega)).2.2
    rw [ColorTables.nbrOK, List.all_eq_true] at h5
    exact List.all_eq_true.1 (h5 _ hq') q.val (hrot q)
  -- the girth: no parallel edges, and no squares when the search runs further
  obtain ⟨g, hgirth, hlimg⟩ : ∃ g, (∀ α : Fin K.ne → ZMod 2, S.toMultigraph.bd α = 0 →
      α ≠ 0 → g ≤ (Finset.univ.filter fun e => α e ≠ 0).card) ∧ K.lim < K.sys + g := by
    rcases hK.hlim with h | ⟨h, hsq⟩
    · exact ⟨3, fun α hα h0 => S.toMultigraph.two_lt_card_support
        (ColorTriangulation.restricted_left_ne_right σ hab) hpar hα h0, h⟩
    · refine ⟨5, fun α hα h0 => S.toMultigraph.four_lt_card_support
        (ColorTriangulation.restricted_left_ne_right σ hab) hpar ?_ hα h0, h⟩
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
      have hnd := (hsq _ (S.left e).2).resolve_left (fun h => h hcol)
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
  -- the searches
  let ty : Fin D.n → ℕ := fun q => q.val % Y.per
  have hsearch : ∀ q0 : Fin D.n, q0.val < Y.per → ty q0 ≤ ty (T.nb cF q0) →
      ∃ D' : SearchData,
      Encodes S.toMultigraph D' Fin.val Fin.val (S.left (σ.num q0))
        (fun e => ty q0 ≤ ty (σ.dart e) ∧ ty q0 ≤ ty (T.nb cF (σ.dart e))) ∧
      (∀ e : Fin K.ne, D'.sig e.val = sigA e) ∧
      D'.dfs (K.lim - 1) (S.right (σ.num q0)).val (sigA (σ.num q0))
        (1 <<< (S.right (σ.num q0)).val) [(σ.num q0).val]
        (D'.step [] (σ.num q0).val) = true ∧
      ∀ (W : List (Fin K.ne × Fin D.nv)) (aux : List ℕ),
        D'.ok ((W.map fun st => st.1.val).reverse) aux = true →
        ColorTriangulation.WalkBound σ K.lim K.sys W := by
    intro q0 hq0 hq0nb
    obtain ⟨hpre, hd0, hstep, hdfs⟩ := hK.start q0 hq0 (by rw [hK.hper]; exact hq0nb)
    -- an edge whose two darts have at least the type of `q0` passes the filter
    have hfil : ∀ e : Fin K.ne,
        (ty q0 ≤ ty (σ.dart e) ∧ ty q0 ≤ ty (T.nb cF (σ.dart e))) →
        q0.val % K.per ≤ K.etab e := by
      intro e he
      have h1 := (hK.dart (K.dart e) (hK.edge e e.2).1).2.2.2
      rw [(hK.edge e e.2).2.1, hK.hper] at h1
      rw [hK.hper]
      exact (le_min he.1 he.2).trans h1
    refine ⟨K.searchData D q0, ?enc, fun _ => rfl, hdfs, fun W aux h => ?ok⟩
    case ok =>
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact ColorTriangulation.walkBound_of_walkOK (a := aF) (b := bF) σ
          (walkOK_of_okWalk S Fin.val Fin.val (fun _ => rfl) (fun _ => rfl) W aux h)
      · exact hcut W aux h
    refine ⟨Fin.val_injective, rfl, ?_, hpre, hd0, ?_, ?_⟩
    · rintro e a v he (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact List.mem_filter.2 ⟨(hK.edge e e.2).2.2.2.1, Nat.ble_eq_true_of_le (hfil e he)⟩
      · exact List.mem_filter.2 ⟨(hK.edge e e.2).2.2.2.2.1, Nat.ble_eq_true_of_le (hfil e he)⟩
    · rintro e a v he (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (((hstep e e.2).resolve_left (not_lt.2 (hfil e he)))).1.1
      · exact (((hstep e e.2).resolve_left (not_lt.2 (hfil e he)))).2.1
    · rintro e a v he (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (((hstep e e.2).resolve_left (not_lt.2 (hfil e he)))).1.2
      · exact (((hstep e e.2).resolve_left (not_lt.2 (hfil e he)))).2.2
  exact ColorTriangulation.lt_chainWeight_of_search hac hbc hab σ sigA C hsigF
    (fun q : Fin D.n => q.val < Y.per) ty (fun q => Y.exists_isAut_lt_per hD hY q)
    Fin.val Fin.val
    hsearch hK.hsys hgirth hlimg x hx hnb

end ColorTables

end Quantum.Stabilizer.ColorSurface
