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
    (hK : K.ValidRest hD Y.per) (x : Fin D.n → ZMod 2)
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
  -- nested cuts, of which enough are closed and odd
  have hcut : ∀ (W : List (Edge D K.c × Fin D.nv)) (aux : List ℕ),
      K.okCutSkip D ((W.map fun st => st.1.1.val).reverse) aux = true →
      ColorTriangulation.WalkBoundRest σ K.lim K.sys W := by
    intro W aux h
    have hcutW := cutOK_spec (K := K) W
    set acc := (W.map fun st => st.1.1.val).reverse with hacc
    have hlen : acc.length = W.length := by simp [hacc]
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
      · have hfun : (fun st : Edge D K.c × Fin D.nv => N j (T.vtx cF (σ.dart st.1))) =
            fun st => Nat.testBit (maskS (L j)) (K.faceL D st.1.1.val + 1) :=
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
          exact List.all_eq_true.1 (h5 _ hq') q.val (mem_rot hD hG q.2)
        · exact hN' _ hj _
    omega
  -- the girth: the restricted lattice is bipartite, without parallel edges or
  -- squares
  have hgirth : ∀ α : Edge D K.c → ZMod 2, S.toMultigraph.bd α = 0 → α ≠ 0 →
      6 ≤ (Finset.univ.filter fun e => α e ≠ 0).card := by
    intro α hα h0
    have h4 : 4 < (Finset.univ.filter fun e => α e ≠ 0).card := by
      refine S.toMultigraph.four_lt_card_support
        (ColorTriangulation.restricted_left_ne_right σ hab) hpar ?_ hα h0
      intro e e₁ e₂ e₃ hl₁ hr₂ hl₃ hr₃
      exact no_square hD hG hK.nopar e e₁ e₂ e₃ (hK.square _ (S.left e).2)
        (congrArg Fin.val hl₁) (congrArg Fin.val hr₂) (congrArg Fin.val hl₃)
        (congrArg Fin.val hr₃)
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
        have hgv : g < D.nv := hq1 ▸ (hD.at q1 q1.2 K.c hG.hc).2.2.2.1
        have hgc : D.col g = K.c := hq1 ▸ (hD.at q1 q1.2 K.c hG.hc).2.2.2.2.1
        obtain ⟨hq2n, hq2v⟩ := vtx_of_mem_rot hD hG hgv hgc hq2
        obtain ⟨q2', hq2'⟩ : ∃ q2' : Fin D.n, q2'.val = q2 := ⟨⟨q2, hq2n⟩, rfl⟩
        subst hq2'
        have hvq : T.vtx cF q2' = T.vtx cF q1 := Fin.ext (hq2v.trans hq1.symm)
        exact ⟨T.nb cF q2', rfl, Or.inr ⟨q2', hvq ▸ hb, rfl⟩⟩
  -- the check of a short closed walk
  have hshortOK : ∀ W : List (Edge D K.c × Fin D.nv),
      K.okShort D ((W.map fun st => st.1.1.val).reverse) = true →
      ColorTriangulation.ShortOK σ W := by
    intro W h
    set acc := (W.map fun st => st.1.1.val).reverse with hacc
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
      have hmem : e.1.val ∈ acc := by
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
      Encodes S.toMultigraph (K.searchDataRest D q0.val) Fin.val
        (fun e : Edge D K.c => e.1.val) (S.left (σ.num q0))
        (fun e => ty q0 ≤ ty (σ.dart e) ∧ ty q0 ≤ ty (T.nb cF (σ.dart e))) ∧
      (K.searchDataRest D q0.val).dfs (K.lim - 1) (S.right (σ.num q0)).val
        (sigA (σ.num q0)) (1 <<< (S.right (σ.num q0)).val) [(σ.num q0).1.val]
        ((K.searchDataRest D q0.val).step [] (σ.num q0).1.val) = true ∧
      ((K.searchDataRest D q0.val).short (σ.num q0).1.val (K.okShort D)).dfs
        (K.lim - K.sys - 1) (S.right (σ.num q0)).val 1 (1 <<< (S.right (σ.num q0)).val)
        [(σ.num q0).1.val] [] = true := by
    intro q0 hq0 hq0nb
    obtain ⟨hpre, hd0, hnear, hdfs, hsh⟩ :=
      hK.start q0.val hq0 (by rw [hK.hper]; exact hq0nb)
    have hnum : (σ.num q0).1.val = K.num D q0.val := edgeNum_val hD hG.hc q0
    rw [ColorTables.searchSubRest] at hdfs
    rw [ColorTables.shortCheck] at hsh
    rw [← hnum] at hpre hd0 hdfs hsh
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
    refine ⟨⟨Fin.val_injective, congrArg (K.left D) hnum.symm, ?_, hpre, hd0, ?_, ?_⟩,
      hdfs, hsh⟩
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
  refine ColorTriangulation.lt_chainWeight_of_search_rest hac hbc hab σ sigA hdet
    (fun q : Fin D.n => q.val < Y.per) ty (fun q => Y.exists_isAut_lt_per hD hY q)
    Fin.val (fun e : Edge D K.c => e.1.val) (fun (q0 : Fin D.n) hq0 hq0nb => ?_)
    (fun (q0 : Fin D.n) hq0 hq0nb => ?_) hK.hsys hgirth
    (by have := hK.hlim; omega) x hx hnb
  · obtain ⟨henc, hdfs, -⟩ := hstart q0 hq0 hq0nb
    refine ⟨K.searchDataRest D q0.val, henc, fun _ => rfl, hdfs, fun W aux h => ?_⟩
    rcases Bool.or_eq_true_iff.1 h with h | h
    · exact ColorTriangulation.walkBoundRest_of_walkOK (a := aF) (b := bF) σ
        (walkOK_of_okWalk S (fun e : Edge D K.c => e.1.val) Fin.val (fun _ => rfl)
          (fun _ => rfl) W aux h)
    · exact hcut W aux h
  · obtain ⟨henc, -, hsh⟩ := hstart q0 hq0 hq0nb
    refine ⟨(K.searchDataRest D q0.val).short (σ.num q0).1.val (K.okShort D),
      henc.short _ _, fun e => ?_, hsh, fun W _ h => hshortOK W h⟩
    by_cases he : e = σ.num q0
    · rw [ite_eq_left he]
      exact ite_eq_left (congrArg (fun e : Edge D K.c => e.1.val) he)
    · rw [ite_eq_right he]
      exact ite_eq_right fun h => he (Subtype.ext (Fin.ext h))

end ColorTables

namespace Tables

variable {D : Tables}

/-- The lower bound of one color certificate with two searches, for an even
distance. -/
theorem le_chainWeight_of_colorTablesRest (hD : D.Valid) {Y : SymTables} (hY : Y.Valid D)
    {K : ColorTables} (hK : K.ValidRest hD Y.per) {d : ℕ} (hd : K.lim + 2 = d) (hde : Even d)
    (x : Fin D.n → ZMod 2) (hx : x ∈ (toTriangulation hD).homologicalCode.cycles)
    (hnb : x ∉ (toTriangulation hD).resBoundaries ⟨K.c, hK.graph.hc⟩) :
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
    {K : ColorTables} (hK : K.ValidRest hD Y.per) {S : ColorSymTables} (hS : S.Valid D)
    (hc : S.perm K.c ≠ K.c) {d : ℕ} (hd : K.lim + 2 = d) (hde : Even d) {X Z : List ℕ}
    (hX : X.Nodup) (hXn : ∀ q ∈ X, q < D.n) (hXs : D.synMask X = 0) (hXl : X.length = d)
    (hZ : Z.Nodup) (hZn : ∀ q ∈ Z, q < D.n) (hZs : D.synMask Z = 0)
    (hXZ : (Z.filter (· ∈ X)).length % 2 = 1) :
    HasCodeDistance (toTriangulation hD).stabilizerCode d :=
  hasCodeDistance_of_lower hD (a := ⟨K.c, hK.graph.hc⟩)
    (b := ⟨S.perm K.c, (hS.perm K.c hK.graph.hc).1⟩) (fun h => hc (congrArg Fin.val h).symm)
    (le_chainWeight_of_colorTablesRest hD hY hK hd hde)
    (S.le_chainWeight hD hS hK.graph.hc (le_chainWeight_of_colorTablesRest hD hY hK hd hde))
    hX hXn hXs hXl hZ hZn hZs hXZ

end Tables

end Quantum.Stabilizer.ColorSurface
