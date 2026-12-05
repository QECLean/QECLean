module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorTables

/-!
# Soundness of the per-color table certificate

`ColorTables.lt_chainWeight`: for valid triangulation tables `D`, symmetry
tables `Y` and a color certificate `K`, every zero-syndrome chain of the color
code of `D` whose restriction to the color `K.c` is not a boundary has weight
more than `K.lim`.

The proof instantiates `lt_chainWeight_of_search` on the types `Fin D.n`,
`Fin D.nv` and `ColorTables.Edge D K.c` (an edge is its smaller triangle),
with the codes `Fin.val`.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

namespace ColorTables

variable {D : Tables} {K : ColorTables}

/-- The edge of a triangle that names an edge is itself. -/
theorem num_edge (e : Edge D K.c) : K.num D e.1.val = e.1.val :=
  Nat.min_eq_left (Nat.le_of_lt e.2)

/-- An edge is a step at its left end. -/
theorem edge_mem_adj_left (hD : D.Valid) (hK : K.Graph D) (e : Edge D K.c) :
    (e.1.val, K.right D e.1.val) ∈ K.adj D (K.left D e.1.val) := by
  have h := mem_adj_left hD hK e.1.2
  rwa [num_edge e] at h

/-- An edge is a step at its right end. -/
theorem edge_mem_adj_right (hD : D.Valid) (hK : K.Graph D) (e : Edge D K.c) :
    (e.1.val, K.left D e.1.val) ∈ K.adj D (K.right D e.1.val) := by
  have h := mem_adj_right hD hK e.1.2
  rwa [num_edge e] at h

/-- Two edges with the same ends are equal, when the restricted lattice has no
parallel edges. -/
theorem edge_eq_of_ends (hD : D.Valid) (hK : K.Graph D)
    (hpar : (Tables.toTriangulation hD).NoPar ⟨K.c, hK.hc⟩) (e e' : Edge D K.c)
    (h1 : K.left D e.1.val = K.left D e'.1.val) (h2 : K.right D e.1.val = K.right D e'.1.val) :
    e = e' := by
  rcases hpar ⟨K.a, hK.ha⟩ ⟨K.b, hK.hb⟩ (fun h => hK.hac (congrArg Fin.val h))
    (fun h => hK.hbc (congrArg Fin.val h)) (fun h => hK.hab (congrArg Fin.val h)) e.1 e'.1
    (Fin.ext h1) (Fin.ext h2) with h | h
  · exact Subtype.ext h
  · exfalso
    have h3 : e.1.val = D.nb K.c e'.1.val := congrArg Fin.val h
    have h4 := e.2
    have h5 := e'.2
    rw [h3, (hD.at e'.1 e'.1.2 K.c hK.hc).2.1] at h4
    omega

/-- What `cutOK` says about a walk: the set is closed under its edges and
contains an odd number of them. -/
theorem cutOK_spec (W : List (Edge D K.c × Fin D.nv)) (M : ℕ)
    (hM : K.cutOK D M ((W.map fun st => st.1.1.val).reverse) = true) :
    (∀ st ∈ W, Nat.testBit M (K.faceL D st.1.1.val + 1) =
      Nat.testBit M (K.faceR D st.1.1.val + 1)) ∧
      Odd (W.filter fun st => Nat.testBit M (K.faceL D st.1.1.val + 1)).length := by
  set acc := (W.map fun st => st.1.1.val).reverse with hacc
  have hmemacc : ∀ st ∈ W, st.1.1.val ∈ acc := fun st hst => by
    rw [hacc, List.mem_reverse]
    exact List.mem_map.2 ⟨st, hst, rfl⟩
  rw [ColorTables.cutOK, Bool.and_eq_true, List.all_eq_true] at hM
  refine ⟨fun st hst => by simpa using hM.1 _ (hmemacc st hst), ?_⟩
  have hodd : (acc.countP fun e => Nat.testBit M (K.faceL D e + 1)) % 2 = 1 :=
    Nat.eq_of_beq_eq_true hM.2
  have hcount : (acc.countP fun e => Nat.testBit M (K.faceL D e + 1)) =
      (W.filter fun st => Nat.testBit M (K.faceL D st.1.1.val + 1)).length := by
    rw [hacc, List.countP_reverse, List.countP_map, List.countP_eq_length_filter]
    rfl
  rw [← hcount]
  exact Nat.odd_iff.2 hodd

/-- A closed walk settled by nested odd cuts. -/
theorem walkBound_of_okCut (hD : D.Valid) (hK : K.Graph D)
    (W : List (Edge D K.c × Fin D.nv)) (aux : List ℕ)
    (h : K.okCut D ((W.map fun st => st.1.1.val).reverse) aux = true) :
    ColorTriangulation.WalkBound (edgeSection hD hK.hc) K.lim K.sys W := by
  classical
  set σ := edgeSection hD hK.hc with hσ
  have hcutW := cutOK_spec (K := K) W
  set acc := (W.map fun st => st.1.1.val).reverse with hacc
  have hlen : acc.length = W.length := by simp [hacc]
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
  exact List.all_eq_true.1 (h5 _ hq') q.val (mem_rot hD hK q.2)

/-- The restricted lattice has no cycle of length four through an edge, when
`SquareOK` holds at its left end. -/
theorem no_square (hD : D.Valid) (hK : K.Graph D)
    (hpar : (Tables.toTriangulation hD).NoPar ⟨K.c, hK.hc⟩) (e e₁ e₂ e₃ : Edge D K.c)
    (hsq : K.SquareOK D (K.left D e.1.val))
    (hl₁ : K.left D e₁.1.val = K.left D e.1.val)
    (hr₂ : K.right D e₂.1.val = K.right D e.1.val)
    (hl₃ : K.left D e₃.1.val = K.left D e₂.1.val)
    (hr₃ : K.right D e₃.1.val = K.right D e₁.1.val) : e₁ = e ∨ e₂ = e := by
  by_contra hno
  rw [not_or] at hno
  have hne₃ : e₃ ≠ e₁ := fun h31 =>
    hno.2 (edge_eq_of_ends hD hK hpar e₂ e (by rw [← hl₃, h31, hl₁]) hr₂)
  have hcol : D.col (K.left D e.1.val) = K.a := (hD.at _ e.1.2 K.a hK.ha).2.2.2.2.1
  have hnd := hsq.resolve_left (fun h => h hcol)
  rw [ColorTables.twoStep, List.nodup_flatMap] at hnd
  have hA : (e.1.val, K.right D e.1.val) ∈ K.adj D (K.left D e.1.val) :=
    edge_mem_adj_left hD hK e
  have hA₁ : (e₁.1.val, K.right D e₁.1.val) ∈ K.adj D (K.left D e.1.val) := by
    have h := edge_mem_adj_left hD hK e₁
    rwa [hl₁] at h
  have hB : (e₂.1.val, K.left D e₂.1.val) ∈ K.adj D (K.right D e.1.val) := by
    have h := edge_mem_adj_right hD hK e₂
    rwa [hr₂] at h
  have hB₁ : (e₃.1.val, K.left D e₂.1.val) ∈ K.adj D (K.right D e₁.1.val) := by
    have h := edge_mem_adj_right hD hK e₃
    rwa [hl₃, hr₃] at h
  obtain ⟨i, hi, hia⟩ := List.getElem_of_mem hA
  obtain ⟨j, hj, hjb⟩ := List.getElem_of_mem hA₁
  have hij : i ≠ j := fun hij => by
    subst hij
    exact hno.1 (Subtype.ext (Fin.ext (congrArg Prod.fst (hjb.symm.trans hia))))
  have hpw := List.pairwise_iff_getElem.1 hnd.2
  have hdis : List.Disjoint
      (((K.adj D (K.right D e.1.val)).filter fun p' => !(Nat.beq p'.1 e.1.val)).map Prod.snd)
      (((K.adj D (K.right D e₁.1.val)).filter fun p' => !(Nat.beq p'.1 e₁.1.val)).map
        Prod.snd) := by
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · have := hpw i j hi hj hlt
      rw [hia, hjb] at this
      exact this
    · have := hpw j i hj hi hlt
      rw [hia, hjb] at this
      exact this.symm
  refine hdis (a := K.left D e₂.1.val) ?_ ?_
  · exact List.mem_map.2 ⟨(e₂.1.val, K.left D e₂.1.val), List.mem_filter.2 ⟨hB,
      (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.2 fun h =>
        hno.2 (Subtype.ext (Fin.ext (Nat.eq_of_beq_eq_true h))))⟩, rfl⟩
  · exact List.mem_map.2 ⟨(e₃.1.val, K.left D e₂.1.val), List.mem_filter.2 ⟨hB₁,
      (Bool.not_eq_true' _).mpr (Bool.eq_false_iff.2 fun h =>
        hne₃ (Subtype.ext (Fin.ext (Nat.eq_of_beq_eq_true h))))⟩, rfl⟩

/-- **Soundness of the table certificate.** -/
theorem lt_chainWeight (hD : D.Valid) {Y : SymTables} (hY : Y.Valid D) (hK : K.Valid hD Y.per)
    (x : Fin D.n → ZMod 2)
    (hx : x ∈ (Tables.toTriangulation hD).homologicalCode.cycles)
    (hnb : x ∉ (Tables.toTriangulation hD).resBoundaries ⟨K.c, hK.graph.hc⟩) :
    K.lim < (Tables.toTriangulation hD).homologicalCode.chainWeight x := by
  classical
  have hG := hK.graph
  set T := Tables.toTriangulation hD with hT
  let cF : Fin 3 := ⟨K.c, hG.hc⟩
  let aF : Fin 3 := ⟨K.a, hG.ha⟩
  let bF : Fin 3 := ⟨K.b, hG.hb⟩
  have hac : aF ≠ cF := fun h => hG.hac (congrArg Fin.val h)
  have hbc : bF ≠ cF := fun h => hG.hbc (congrArg Fin.val h)
  have hab : aF ≠ bF := fun h => hG.hab (congrArg Fin.val h)
  let σ : EdgeSection T cF (Edge D K.c) := edgeSection hD hG.hc
  set S := T.restricted aF bF σ with hS
  have hpar : ∀ e e' : Edge D K.c, S.left e = S.left e' → S.right e = S.right e' → e = e' :=
    fun e e' h1 h2 => edge_eq_of_ends hD hG hK.nopar e e' (congrArg Fin.val h1)
      (congrArg Fin.val h2)
  -- the signatures detect the homology
  let sigA : Edge D K.c → ℕ := fun e => K.sig e.1.val
  have hdet : ∀ y ∈ T.resCycles cF, y ∉ T.resBoundaries cF →
      ∃ i, sigBit sigA i (σ.chain y) ≠ 0 := fun y hy hynb =>
    ColorTriangulation.exists_sigBit_ne_zero_of_detects σ hK.detects
      (fun q : Fin D.n => hK.sig_nb q.val q.2) hy hynb
  -- the girth: no parallel edges, and no squares when the search runs further
  obtain ⟨g, hgirth, hlimg⟩ : ∃ g, (∀ α : Edge D K.c → ZMod 2,
      S.toMultigraph.bd α = 0 → α ≠ 0 →
      g ≤ (Finset.univ.filter fun e => α e ≠ 0).card) ∧ K.lim < K.sys + g := by
    rcases hK.hlim with h | ⟨h, hsq⟩
    · exact ⟨3, fun α hα h0 => S.toMultigraph.two_lt_card_support
        (ColorTriangulation.restricted_left_ne_right σ hab) hpar hα h0, h⟩
    · refine ⟨5, fun α hα h0 => S.toMultigraph.four_lt_card_support
        (ColorTriangulation.restricted_left_ne_right σ hab) hpar ?_ hα h0, h⟩
      intro e e₁ e₂ e₃ hl₁ hr₂ hl₃ hr₃
      exact no_square hD hG hK.nopar e e₁ e₂ e₃ (hsq _ (S.left e).2) (congrArg Fin.val hl₁)
        (congrArg Fin.val hr₂) (congrArg Fin.val hl₃) (congrArg Fin.val hr₃)
  -- the searches
  let ty : Fin D.n → ℕ := fun q => q.val % Y.per
  have hsearch : ∀ q0 : Fin D.n, q0.val < Y.per → ty q0 ≤ ty (T.nb cF q0) →
      ∃ D' : SearchData,
      Encodes S.toMultigraph D' Fin.val (fun e : Edge D K.c => e.1.val) (S.left (σ.num q0))
        (fun e => ty q0 ≤ ty (σ.dart e) ∧ ty q0 ≤ ty (T.nb cF (σ.dart e))) ∧
      (∀ e : Edge D K.c, D'.sig e.1.val = sigA e) ∧
      D'.dfs (K.lim - 1) (S.right (σ.num q0)).val (sigA (σ.num q0))
        (1 <<< (S.right (σ.num q0)).val) [(σ.num q0).1.val]
        (D'.step [] (σ.num q0).1.val) = true ∧
      ∀ (W : List (Edge D K.c × Fin D.nv)) (aux : List ℕ),
        D'.ok ((W.map fun st => st.1.1.val).reverse) aux = true →
        ColorTriangulation.WalkBound σ K.lim K.sys W := by
    intro q0 hq0 hq0nb
    obtain ⟨hpre, hd0, hnear, hdfs⟩ := hK.start q0.val hq0 (by rw [hK.hper]; exact hq0nb)
    have hnum : (σ.num q0).1.val = K.num D q0.val := edgeNum_val hD hG.hc q0
    rw [← hnum] at hpre hd0 hdfs
    -- an edge whose two darts have at least the type of `q0` passes the filter
    have hfil : ∀ e : Edge D K.c,
        (ty q0 ≤ ty (σ.dart e) ∧ ty q0 ≤ ty (T.nb cF (σ.dart e))) →
        q0.val % K.per ≤ K.etab D e.1.val := by
      intro e he
      change q0.val % K.per ≤ min (e.1.val % K.per) (D.nb K.c e.1.val % K.per)
      rw [hK.hper]
      exact le_min he.1 he.2
    have hstep : ∀ e : Edge D K.c,
        (ty q0 ≤ ty (σ.dart e) ∧ ty q0 ≤ ty (T.nb cF (σ.dart e))) →
        K.StepOK (K.sclass q0.val) (K.left D e.1.val) (K.right D e.1.val) (K.sig e.1.val) ∧
          K.StepOK (K.sclass q0.val) (K.right D e.1.val) (K.left D e.1.val)
            (K.sig e.1.val) := by
      intro e he
      have h := stepOK_of_near hD hG hK.slot hnear e.1.2
        (by rw [num_edge e]; exact hfil e he)
      rwa [num_edge e] at h
    refine ⟨K.searchData D q0.val, ?enc, fun _ => rfl, hdfs, fun W aux h => ?ok⟩
    case ok =>
      rcases Bool.or_eq_true_iff.1 h with h | h
      · exact ColorTriangulation.walkBound_of_walkOK (a := aF) (b := bF) σ
          (walkOK_of_okWalk S (fun e : Edge D K.c => e.1.val) Fin.val (fun _ => rfl)
            (fun _ => rfl) W aux h)
      · exact walkBound_of_okCut hD hG W aux h
    refine ⟨Fin.val_injective, congrArg (K.left D) hnum.symm, ?_, hpre, hd0, ?_, ?_⟩
    · rintro e a v he (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact List.mem_filter.2 ⟨edge_mem_adj_left hD hG e,
          Nat.ble_eq_true_of_le (hfil e he)⟩
      · exact List.mem_filter.2 ⟨edge_mem_adj_right hD hG e,
          Nat.ble_eq_true_of_le (hfil e he)⟩
    · rintro e a v he (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (hstep e he).1.1
      · exact (hstep e he).2.1
    · rintro e a v he (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
      · exact (hstep e he).1.2
      · exact (hstep e he).2.2
  exact ColorTriangulation.lt_chainWeight_of_search hac hbc hab σ sigA hdet
    (fun q : Fin D.n => q.val < Y.per) ty (fun q => Y.exists_isAut_lt_per hD hY q)
    Fin.val (fun e : Edge D K.c => e.1.val)
    hsearch hK.hsys hgirth hlimg x hx hnb

end ColorTables

end Quantum.Stabilizer.ColorSurface
