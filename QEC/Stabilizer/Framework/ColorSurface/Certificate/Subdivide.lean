module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Tables
public import QEC.Stabilizer.Framework.ColorSurface.Subdivision

/-!
# Midpoint subdivision of table triangulations

`Tables.subdivide` computes the midpoint subdivision of a table triangulation:
no table is stored for it. The triangle `q` becomes the triangles `4 q + i`,
the corner at its vertex of color `i` for `i < 3` and the center for `i = 3`.
The new vertices are the midpoints of the sides, which `SideTables` numbers.

* `Tables.subdivide_valid`: the subdivision of valid tables is valid.
* `SideTables.subdivide`, `SideTables.subdivide_valid`: the sides of the
  subdivision, numbered without a table, so that the construction iterates.
* `Tables.subdivision`: the triangulation of `D.subdivide S` is the
  subdivision of the triangulation of `D` (`ColorTriangulation.Subdivision`).

A fine-grained color code of side two or four is then given by the tables of
its base tiling alone.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

/-- Three distinct colors add up to `3`. -/
lemma val_add_val_add_val {x y i : Fin 3} (hxy : x ≠ y) (hxi : x ≠ i) (hyi : y ≠ i) :
    x.val + y.val + i.val = 3 := by
  revert x y i
  decide

/-- A numbering of the sides of a table triangulation. -/
structure SideTables where
  /-- The number of sides. -/
  ne : ℕ
  /-- `num c q`: the side of `q` opposite its vertex of color `c`. -/
  num : ℕ → ℕ → ℕ
  /-- A triangle on a side. -/
  dart : ℕ → ℕ
  /-- The color of a side: that of the vertex opposite to it. -/
  scol : ℕ → ℕ

namespace SideTables

variable (D : Tables) (S : SideTables)

/-- The local conditions at the side of color `c` of the triangle `q`. -/
def OKAt (c q : ℕ) : Prop :=
  S.num c q < S.ne ∧ S.num c (D.nb c q) = S.num c q ∧ S.scol (S.num c q) = c ∧
    (S.dart (S.num c q) = q ∨ S.dart (S.num c q) = D.nb c q)

/-- The local conditions at a side. -/
def SideOK (e : ℕ) : Prop :=
  S.dart e < D.n ∧ S.scol e < 3 ∧ S.num (S.scol e) (S.dart e) = e

instance (c q : ℕ) : Decidable (S.OKAt D c q) := by
  unfold OKAt
  infer_instance

instance (e : ℕ) : Decidable (S.SideOK D e) := by
  unfold SideOK
  infer_instance

/-- The tables number the sides of `D`. -/
structure Valid : Prop where
  tri : ∀ q < D.n, S.OKAt D 0 q ∧ S.OKAt D 1 q ∧ S.OKAt D 2 q
  side : ∀ e < S.ne, S.SideOK D e

/-- The Boolean check of `Valid.tri` on a range of triangles. -/
def checkIn (lo hi : ℕ) : Bool :=
  allIn lo hi fun q => decide (S.OKAt D 0 q ∧ S.OKAt D 1 q ∧ S.OKAt D 2 q)

theorem ok_of_checkIn {lo hi : ℕ} (h : S.checkIn D lo hi = true) :
    ∀ q, lo ≤ q → q < hi → S.OKAt D 0 q ∧ S.OKAt D 1 q ∧ S.OKAt D 2 q := forall_of_allIn h

/-- The Boolean check of `Valid.side` on a range of sides. -/
def sideIn (lo hi : ℕ) : Bool := allIn lo hi fun e => decide (S.SideOK D e)

theorem ok_of_sideIn {lo hi : ℕ} (h : S.sideIn D lo hi = true) :
    ∀ e, lo ≤ e → e < hi → S.SideOK D e := forall_of_allIn h

variable {D S}

theorem Valid.at (h : S.Valid D) (q : ℕ) (hq : q < D.n) (c : ℕ) (hc : c < 3) : S.OKAt D c q := by
  obtain ⟨h0, h1, h2⟩ := h.tri q hq
  interval_cases c
  · exact h0
  · exact h1
  · exact h2

/-- Two triangles have the same side of color `c` iff they are equal or
adjacent across it. -/
theorem Valid.num_eq_iff (hD : D.Valid) (h : S.Valid D) {c p q : ℕ} (hc : c < 3)
    (hp : p < D.n) (hq : q < D.n) : S.num c p = S.num c q ↔ p = q ∨ p = D.nb c q := by
  refine ⟨fun he => ?_, fun he => ?_⟩
  · have hpp := (hD.at p hp c hc).2.1
    have hqq := (hD.at q hq c hc).2.1
    rcases (h.at p hp c hc).2.2.2 with h1 | h1 <;> rcases (h.at q hq c hc).2.2.2 with h2 | h2
    · exact Or.inl (by rw [← h1, he, h2])
    · exact Or.inr (by rw [← h1, he, h2])
    · refine Or.inr ?_
      have : D.nb c p = q := by rw [← h1, he, h2]
      rw [← this, hpp]
    · refine Or.inl ?_
      have : D.nb c p = D.nb c q := by rw [← h1, he, h2]
      rw [← hpp, this, hqq]
  · rcases he with rfl | rfl
    · rfl
    · exact (h.at q hq c hc).2.1

end SideTables

namespace Tables

variable (D : Tables) (S : SideTables)

/-- **The midpoint subdivision of a table triangulation.** -/
def subdivide : Tables where
  n := 4 * D.n
  nv := D.nv + S.ne
  nb := fun x q' => if q' % 4 = 3 then 4 * (q' / 4) + x
    else if q' % 4 = x then 4 * (q' / 4) + 3
    else 4 * D.nb (3 - x - q' % 4) (q' / 4) + q' % 4
  vtx := fun x q' => if q' % 4 = x then D.vtx x (q' / 4) else D.nv + S.num x (q' / 4)
  col := fun v => if v < D.nv then D.col v else S.scol (v - D.nv)
  lrep := fun v => if v < D.nv then 4 * D.lrep v + D.col v else 4 * S.dart (v - D.nv) + 3
  lrank := fun c q' => if q' % 4 = c then D.lrank c (q' / 4)
    else if S.dart (S.num c (q' / 4)) = q' / 4 then (if q' % 4 = 3 then 0 else 1)
    else (if q' % 4 = 3 then 3 else 2)

@[simp] theorem subdivide_n : (D.subdivide S).n = 4 * D.n := rfl

@[simp] theorem subdivide_nv : (D.subdivide S).nv = D.nv + S.ne := rfl

theorem subdivide_nb (x q' : ℕ) : (D.subdivide S).nb x q' =
    if q' % 4 = 3 then 4 * (q' / 4) + x
    else if q' % 4 = x then 4 * (q' / 4) + 3
    else 4 * D.nb (3 - x - q' % 4) (q' / 4) + q' % 4 := rfl

theorem subdivide_vtx (x q' : ℕ) : (D.subdivide S).vtx x q' =
    if q' % 4 = x then D.vtx x (q' / 4) else D.nv + S.num x (q' / 4) := rfl

theorem subdivide_col (v : ℕ) : (D.subdivide S).col v =
    if v < D.nv then D.col v else S.scol (v - D.nv) := rfl

theorem subdivide_lrep (v : ℕ) : (D.subdivide S).lrep v =
    if v < D.nv then 4 * D.lrep v + D.col v else 4 * S.dart (v - D.nv) + 3 := rfl

theorem subdivide_lrank (c q' : ℕ) : (D.subdivide S).lrank c q' =
    if q' % 4 = c then D.lrank c (q' / 4)
    else if S.dart (S.num c (q' / 4)) = q' / 4 then (if q' % 4 = 3 then 0 else 1)
    else (if q' % 4 = 3 then 3 else 2) := rfl

theorem sub_nb_center (x q : ℕ) : (D.subdivide S).nb x (4 * q + 3) = 4 * q + x := by
  have h1 : (4 * q + 3) % 4 = 3 := by omega
  have h2 : (4 * q + 3) / 4 = q := by omega
  rw [subdivide_nb, h1, h2, ite_eq_left rfl]

theorem sub_nb_self (x q : ℕ) (hx : x < 3) :
    (D.subdivide S).nb x (4 * q + x) = 4 * q + 3 := by
  have h1 : (4 * q + x) % 4 = x := by omega
  have h2 : (4 * q + x) / 4 = q := by omega
  rw [subdivide_nb, h1, h2, ite_eq_right (show ¬ x = 3 by omega), ite_eq_left rfl]

theorem sub_nb_corner (x i q : ℕ) (hi : i < 3) (hix : i ≠ x) :
    (D.subdivide S).nb x (4 * q + i) = 4 * D.nb (3 - x - i) q + i := by
  have h1 : (4 * q + i) % 4 = i := by omega
  have h2 : (4 * q + i) / 4 = q := by omega
  rw [subdivide_nb, h1, h2, ite_eq_right (show ¬ i = 3 by omega), ite_eq_right hix]

theorem sub_vtx_self (x q : ℕ) (hx : x < 4) :
    (D.subdivide S).vtx x (4 * q + x) = D.vtx x q := by
  have h1 : (4 * q + x) % 4 = x := by omega
  have h2 : (4 * q + x) / 4 = q := by omega
  rw [subdivide_vtx, h1, h2, ite_eq_left rfl]

theorem sub_vtx_other (x i q : ℕ) (hi : i < 4) (hix : i ≠ x) :
    (D.subdivide S).vtx x (4 * q + i) = D.nv + S.num x q := by
  have h1 : (4 * q + i) % 4 = i := by omega
  have h2 : (4 * q + i) / 4 = q := by omega
  rw [subdivide_vtx, h1, h2, ite_eq_right hix]

theorem sub_col_old (v : ℕ) (hv : v < D.nv) : (D.subdivide S).col v = D.col v := by
  rw [subdivide_col, ite_eq_left hv]

theorem sub_col_mid (e : ℕ) : (D.subdivide S).col (D.nv + e) = S.scol e := by
  rw [subdivide_col, ite_eq_right (show ¬ D.nv + e < D.nv by omega), Nat.add_sub_cancel_left]

theorem sub_lrep_old (v : ℕ) (hv : v < D.nv) :
    (D.subdivide S).lrep v = 4 * D.lrep v + D.col v := by
  rw [subdivide_lrep, ite_eq_left hv]

theorem sub_lrep_mid (e : ℕ) : (D.subdivide S).lrep (D.nv + e) = 4 * S.dart e + 3 := by
  rw [subdivide_lrep, ite_eq_right (show ¬ D.nv + e < D.nv by omega), Nat.add_sub_cancel_left]

theorem sub_lrank_self (c q : ℕ) (hc : c < 4) :
    (D.subdivide S).lrank c (4 * q + c) = D.lrank c q := by
  have h1 : (4 * q + c) % 4 = c := by omega
  have h2 : (4 * q + c) / 4 = q := by omega
  rw [subdivide_lrank, h1, h2, ite_eq_left rfl]

theorem sub_lrank_other (c i q : ℕ) (hi : i < 4) (hic : i ≠ c) :
    (D.subdivide S).lrank c (4 * q + i) =
      if S.dart (S.num c q) = q then (if i = 3 then 0 else 1) else (if i = 3 then 3 else 2) := by
  have h1 : (4 * q + i) % 4 = i := by omega
  have h2 : (4 * q + i) / 4 = q := by omega
  rw [subdivide_lrank, h1, h2, ite_eq_right hic]

variable {D S}

/-- The conditions of `Valid` at the center of a triangle. -/
theorem okAt_center (hS : S.Valid D) {c q : ℕ} (hc : c < 3) (hq : q < D.n) :
    (D.subdivide S).OKAt c (4 * q + 3) := by
  obtain ⟨hn, -, hsc, -⟩ := hS.at q hq c hc
  have h3c : (3 : ℕ) ≠ c := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_nb_center D S c q, subdivide_n]
    omega
  · rw [sub_nb_center D S c q, sub_nb_self D S c q hc]
  · rw [sub_nb_center D S c q]
    omega
  · rw [sub_vtx_other D S c 3 q (by omega) h3c, subdivide_nv]
    omega
  · rw [sub_vtx_other D S c 3 q (by omega) h3c, sub_col_mid, hsc]
  · intro a ha hac
    rw [sub_nb_center D S c q, sub_vtx_other D S a c q (by omega) (Ne.symm hac),
      sub_vtx_other D S a 3 q (by omega) (by omega)]
  · rw [sub_vtx_other D S c 3 q (by omega) h3c, sub_lrep_mid]
    by_cases hdq : S.dart (S.num c q) = q
    · exact Or.inl (by rw [hdq])
    · obtain ⟨a, ha, hac⟩ : ∃ a, a < 3 ∧ a ≠ c := ⟨(c + 1) % 3, by omega, by omega⟩
      refine Or.inr ⟨a, ha, hac, ?_⟩
      rw [sub_nb_center D S a q, sub_lrank_other D S c a q (by omega) hac, ite_eq_right hdq,
        ite_eq_right (show ¬ a = 3 by omega), sub_lrank_other D S c 3 q (by omega) h3c,
        ite_eq_right hdq, ite_eq_left rfl]
      omega

/-- The conditions of `Valid` at the corner of a triangle at its vertex of
the color considered. -/
theorem okAt_self (hD : D.Valid) {c q : ℕ} (hc : c < 3) (hq : q < D.n) :
    (D.subdivide S).OKAt c (4 * q + c) := by
  obtain ⟨-, -, -, hv, hcol, -, hlink⟩ := hD.at q hq c hc
  have h3c : (3 : ℕ) ≠ c := by omega
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_nb_self D S c q hc, subdivide_n]
    omega
  · rw [sub_nb_self D S c q hc, sub_nb_center D S c q]
  · rw [sub_nb_self D S c q hc]
    omega
  · rw [sub_vtx_self D S c q (by omega), subdivide_nv]
    omega
  · rw [sub_vtx_self D S c q (by omega), sub_col_old D S _ hv, hcol]
  · intro a ha hac
    rw [sub_nb_self D S c q hc, sub_vtx_other D S a 3 q (by omega) (by omega),
      sub_vtx_other D S a c q (by omega) (Ne.symm hac)]
  · rw [sub_vtx_self D S c q (by omega), sub_lrep_old D S _ hv, hcol]
    rcases hlink with hrep | ⟨a, ha, hac, hlt⟩
    · exact Or.inl (by rw [hrep])
    · refine Or.inr ⟨3 - c - a, by omega, by omega, ?_⟩
      have h3 : 3 - (3 - c - a) - c = a := by omega
      rw [sub_nb_corner D S (3 - c - a) c q hc (by omega), h3,
        sub_lrank_self D S c (D.nb a q) (by omega), sub_lrank_self D S c q (by omega)]
      exact hlt

/-- The conditions of `Valid` at a corner of a triangle at a vertex of another
color. -/
theorem okAt_corner (hD : D.Valid) (hS : S.Valid D) {c i q : ℕ} (hc : c < 3) (hi : i < 3)
    (hic : i ≠ c) (hq : q < D.n) : (D.subdivide S).OKAt c (4 * q + i) := by
  have hy : 3 - c - i < 3 := by omega
  obtain ⟨hyn, hynn, hyne, -, -, hyv, -⟩ := hD.at q hq (3 - c - i) hy
  obtain ⟨hn, hnn, hsc, hd⟩ := hS.at q hq c hc
  obtain ⟨-, hnny, -, -⟩ := hS.at q hq (3 - c - i) hy
  have hcn : D.nb c q < D.n := (hD.at q hq c hc).1
  have hcnn : D.nb c (D.nb c q) = q := (hD.at q hq c hc).2.1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [sub_nb_corner D S c i q hi hic, subdivide_n]
    omega
  · rw [sub_nb_corner D S c i q hi hic, sub_nb_corner D S c i _ hi hic, hynn]
  · rw [sub_nb_corner D S c i q hi hic]
    omega
  · rw [sub_vtx_other D S c i q (by omega) hic, subdivide_nv]
    omega
  · rw [sub_vtx_other D S c i q (by omega) hic, sub_col_mid, hsc]
  · intro a ha hac
    rw [sub_nb_corner D S c i q hi hic]
    by_cases hai : a = i
    · subst hai
      rw [sub_vtx_self D S a _ (by omega), sub_vtx_self D S a q (by omega)]
      exact hyv a ha (by omega)
    · have hay : a = 3 - c - i := by omega
      rw [sub_vtx_other D S a i _ (by omega) (Ne.symm hai),
        sub_vtx_other D S a i q (by omega) (Ne.symm hai), hay, hnny]
  · refine Or.inr ?_
    by_cases hdq : S.dart (S.num c q) = q
    · refine ⟨i, hi, hic, ?_⟩
      rw [sub_nb_self D S i q hi, sub_lrank_other D S c 3 q (by omega) (by omega), ite_eq_left hdq,
        ite_eq_left rfl, sub_lrank_other D S c i q (by omega) hic, ite_eq_left hdq,
        ite_eq_right (show ¬ i = 3 by omega)]
      omega
    · have hdq' : S.dart (S.num c q) = D.nb c q := hd.resolve_left hdq
      refine ⟨3 - c - i, hy, by omega, ?_⟩
      have h3 : 3 - (3 - c - i) - i = c := by omega
      rw [sub_nb_corner D S (3 - c - i) i q hi (by omega), h3,
        sub_lrank_other D S c i (D.nb c q) (by omega) hic, hnn, ite_eq_left hdq',
        ite_eq_right (show ¬ i = 3 by omega), sub_lrank_other D S c i q (by omega) hic,
        ite_eq_right hdq, ite_eq_right (show ¬ i = 3 by omega)]
      omega

/-- **The subdivision of valid tables is valid.** -/
theorem subdivide_valid (hD : D.Valid) (hS : S.Valid D) : (D.subdivide S).Valid := by
  have key : ∀ c < 3, ∀ q' < 4 * D.n, (D.subdivide S).OKAt c q' := by
    intro c hc q' hq'
    have hq : q' / 4 < D.n := by omega
    have hmod : q' % 4 < 4 := Nat.mod_lt _ (by decide)
    have hdm : q' = 4 * (q' / 4) + q' % 4 := (Nat.div_add_mod q' 4).symm
    rw [hdm]
    by_cases h3 : q' % 4 = 3
    · rw [h3]
      exact okAt_center hS hc hq
    · by_cases hcc : q' % 4 = c
      · rw [hcc]
        exact okAt_self hD hc hq
      · exact okAt_corner hD hS hc (by omega) hcc hq
  intro q' hq'
  exact ⟨key 0 (by decide) q' hq', key 1 (by decide) q' hq', key 2 (by decide) q' hq'⟩

end Tables

namespace SideTables

variable (S : SideTables) (D : Tables)

/-- The sides of the subdivision: first the three sides inside each triangle,
`3 q + x` between the center of `q` and its corner of color `x`, then the two
halves of each side. -/
def subdivide : SideTables where
  ne := 3 * D.n + 2 * S.ne
  num := fun x q' => if q' % 4 = 3 ∨ q' % 4 = x then 3 * (q' / 4) + x
    else 3 * D.n + 2 * S.num (3 - x - q' % 4) (q' / 4) + (if q' % 4 < x then 0 else 1)
  dart := fun e => if e < 3 * D.n then 4 * (e / 3) + 3
    else 4 * S.dart ((e - 3 * D.n) / 2) +
      (if (e - 3 * D.n) % 2 = 0 then 1 - (S.scol ((e - 3 * D.n) / 2) + 1) / 2
        else 2 - S.scol ((e - 3 * D.n) / 2) / 2)
  scol := fun e => if e < 3 * D.n then e % 3
    else (if (e - 3 * D.n) % 2 = 0 then 2 - S.scol ((e - 3 * D.n) / 2) / 2
      else 1 - (S.scol ((e - 3 * D.n) / 2) + 1) / 2)

@[simp] theorem subdivide_ne : (S.subdivide D).ne = 3 * D.n + 2 * S.ne := rfl

theorem subdivide_num (x q' : ℕ) : (S.subdivide D).num x q' =
    if q' % 4 = 3 ∨ q' % 4 = x then 3 * (q' / 4) + x
    else 3 * D.n + 2 * S.num (3 - x - q' % 4) (q' / 4) + (if q' % 4 < x then 0 else 1) := rfl

theorem subdivide_dart (e : ℕ) : (S.subdivide D).dart e =
    if e < 3 * D.n then 4 * (e / 3) + 3
    else 4 * S.dart ((e - 3 * D.n) / 2) +
      (if (e - 3 * D.n) % 2 = 0 then 1 - (S.scol ((e - 3 * D.n) / 2) + 1) / 2
        else 2 - S.scol ((e - 3 * D.n) / 2) / 2) := rfl

theorem subdivide_scol (e : ℕ) : (S.subdivide D).scol e =
    if e < 3 * D.n then e % 3
    else (if (e - 3 * D.n) % 2 = 0 then 2 - S.scol ((e - 3 * D.n) / 2) / 2
      else 1 - (S.scol ((e - 3 * D.n) / 2) + 1) / 2) := rfl

theorem sub_num_in (x i q : ℕ) (hi : i < 4) (h : i = 3 ∨ i = x) :
    (S.subdivide D).num x (4 * q + i) = 3 * q + x := by
  have h1 : (4 * q + i) % 4 = i := by omega
  have h2 : (4 * q + i) / 4 = q := by omega
  rw [subdivide_num, h1, h2, ite_eq_left h]

theorem sub_num_half (x i q : ℕ) (hi : i < 3) (hix : i ≠ x) :
    (S.subdivide D).num x (4 * q + i) =
      3 * D.n + 2 * S.num (3 - x - i) q + (if i < x then 0 else 1) := by
  have h1 : (4 * q + i) % 4 = i := by omega
  have h2 : (4 * q + i) / 4 = q := by omega
  rw [subdivide_num, h1, h2, ite_eq_right (show ¬ (i = 3 ∨ i = x) by omega)]

theorem sub_dart_in (e : ℕ) (he : e < 3 * D.n) : (S.subdivide D).dart e = 4 * (e / 3) + 3 := by
  rw [subdivide_dart, ite_eq_left he]

theorem sub_scol_in (e : ℕ) (he : e < 3 * D.n) : (S.subdivide D).scol e = e % 3 := by
  rw [subdivide_scol, ite_eq_left he]

/-- The half `t` of the side `f`, as a side of the subdivision. -/
theorem sub_dart_half (f t : ℕ) (ht : t < 2) :
    (S.subdivide D).dart (3 * D.n + 2 * f + t) = 4 * S.dart f +
      (if t = 0 then 1 - (S.scol f + 1) / 2 else 2 - S.scol f / 2) := by
  have h0 : ¬ 3 * D.n + 2 * f + t < 3 * D.n := by omega
  have h1 : (3 * D.n + 2 * f + t - 3 * D.n) / 2 = f := by omega
  have h2 : (3 * D.n + 2 * f + t - 3 * D.n) % 2 = t := by omega
  rw [subdivide_dart, ite_eq_right h0, h1, h2]

theorem sub_scol_half (f t : ℕ) (ht : t < 2) :
    (S.subdivide D).scol (3 * D.n + 2 * f + t) =
      (if t = 0 then 2 - S.scol f / 2 else 1 - (S.scol f + 1) / 2) := by
  have h0 : ¬ 3 * D.n + 2 * f + t < 3 * D.n := by omega
  have h1 : (3 * D.n + 2 * f + t - 3 * D.n) / 2 = f := by omega
  have h2 : (3 * D.n + 2 * f + t - 3 * D.n) % 2 = t := by omega
  rw [subdivide_scol, ite_eq_right h0, h1, h2]

variable {S D}

/-- The side numbering of the subdivision, at a side inside a triangle. -/
theorem sub_okAt_in {c i q : ℕ} (hc : c < 3) (hi : i < 4) (h : i = 3 ∨ i = c) (hq : q < D.n) :
    (S.subdivide D).OKAt (D.subdivide S) c (4 * q + i) := by
  have hnum : (S.subdivide D).num c (4 * q + i) = 3 * q + c := sub_num_in S D c i q hi h
  have hlt : 3 * q + c < 3 * D.n := by omega
  have hd3 : (3 * q + c) / 3 = q := by omega
  have hm3 : (3 * q + c) % 3 = c := by omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnum, subdivide_ne]
    omega
  · rw [hnum]
    rcases h with rfl | rfl
    · rw [Tables.sub_nb_center D S c q, sub_num_in S D c c q (by omega) (Or.inr rfl)]
    · rw [Tables.sub_nb_self D S i q hc, sub_num_in S D i 3 q (by omega) (Or.inl rfl)]
  · rw [hnum, sub_scol_in S D _ hlt, hm3]
  · rw [hnum, sub_dart_in S D _ hlt, hd3]
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Tables.sub_nb_self D S i q hc).symm

/-- The side numbering of the subdivision, at half of a side. -/
theorem sub_okAt_half (hS : S.Valid D) {c i q : ℕ} (hc : c < 3) (hi : i < 3)
    (hic : i ≠ c) (hq : q < D.n) :
    (S.subdivide D).OKAt (D.subdivide S) c (4 * q + i) := by
  have hy : 3 - c - i < 3 := by omega
  obtain ⟨hn, hnn, hsc, hd⟩ := hS.at q hq (3 - c - i) hy
  have hnum := sub_num_half S D c i q hi hic
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hnum, subdivide_ne]
    by_cases hlt : i < c
    · rw [ite_eq_left hlt]
      omega
    · rw [ite_eq_right hlt]
      omega
  · rw [Tables.sub_nb_corner D S c i q hi hic, sub_num_half S D c i _ hi hic, hnn, hnum]
  · rw [hnum]
    by_cases hlt : i < c
    · rw [ite_eq_left hlt, sub_scol_half S D _ 0 (by omega), ite_eq_left rfl, hsc]
      omega
    · rw [ite_eq_right hlt, sub_scol_half S D _ 1 (by omega), ite_eq_right (by decide), hsc]
      omega
  · rw [hnum, Tables.sub_nb_corner D S c i q hi hic]
    by_cases hlt : i < c
    · have h3 : 1 - (3 - c - i + 1) / 2 = i := by omega
      rw [ite_eq_left hlt, sub_dart_half S D _ 0 (by omega), ite_eq_left rfl, hsc, h3]
      rcases hd with hd | hd
      · exact Or.inl (by rw [hd])
      · exact Or.inr (by rw [hd])
    · have h3 : 2 - (3 - c - i) / 2 = i := by omega
      rw [ite_eq_right hlt, sub_dart_half S D _ 1 (by omega), ite_eq_right (by decide), hsc, h3]
      rcases hd with hd | hd
      · exact Or.inl (by rw [hd])
      · exact Or.inr (by rw [hd])

/-- The conditions at a side of the subdivision. -/
theorem sub_sideOK (hS : S.Valid D) {e : ℕ} (he : e < 3 * D.n + 2 * S.ne) :
    (S.subdivide D).SideOK (D.subdivide S) e := by
  by_cases hlt : e < 3 * D.n
  · refine ⟨?_, ?_, ?_⟩
    · rw [sub_dart_in S D e hlt, Tables.subdivide_n]
      omega
    · rw [sub_scol_in S D e hlt]
      omega
    · rw [sub_dart_in S D e hlt, sub_scol_in S D e hlt,
        sub_num_in S D (e % 3) 3 (e / 3) (by omega) (Or.inl rfl)]
      omega
  · obtain ⟨f, t, ht, rfl⟩ : ∃ f t, t < 2 ∧ e = 3 * D.n + 2 * f + t :=
      ⟨(e - 3 * D.n) / 2, (e - 3 * D.n) % 2, by omega, by omega⟩
    have hf : f < S.ne := by omega
    obtain ⟨hd, hsc, hnum⟩ := hS.side f hf
    by_cases ht0 : t = 0
    · subst ht0
      refine ⟨?_, ?_, ?_⟩
      · rw [sub_dart_half S D f 0 (by omega), ite_eq_left rfl, Tables.subdivide_n]
        omega
      · rw [sub_scol_half S D f 0 (by omega), ite_eq_left rfl]
        omega
      · have h3 : 3 - (2 - S.scol f / 2) - (1 - (S.scol f + 1) / 2) = S.scol f := by omega
        rw [sub_dart_half S D f 0 (by omega), sub_scol_half S D f 0 (by omega), ite_eq_left rfl,
          ite_eq_left rfl, sub_num_half S D _ _ _ (by omega) (by omega), h3, hnum,
          ite_eq_left (show 1 - (S.scol f + 1) / 2 < 2 - S.scol f / 2 by omega)]
    · have ht1 : t = 1 := by omega
      subst ht1
      refine ⟨?_, ?_, ?_⟩
      · rw [sub_dart_half S D f 1 (by omega), ite_eq_right (by decide), Tables.subdivide_n]
        omega
      · rw [sub_scol_half S D f 1 (by omega), ite_eq_right (by decide)]
        omega
      · have h3 : 3 - (1 - (S.scol f + 1) / 2) - (2 - S.scol f / 2) = S.scol f := by omega
        rw [sub_dart_half S D f 1 (by omega), sub_scol_half S D f 1 (by omega),
          ite_eq_right (by decide), ite_eq_right (by decide),
          sub_num_half S D _ _ _ (by omega) (by omega), h3, hnum,
          ite_eq_right (show ¬ 2 - S.scol f / 2 < 1 - (S.scol f + 1) / 2 by omega)]

/-- **The side numbering of the subdivision is valid.** -/
theorem subdivide_valid (hS : S.Valid D) : (S.subdivide D).Valid (D.subdivide S) := by
  have key : ∀ c < 3, ∀ q' < 4 * D.n, (S.subdivide D).OKAt (D.subdivide S) c q' := by
    intro c hc q' hq'
    have hq : q' / 4 < D.n := by omega
    have hmod : q' % 4 < 4 := Nat.mod_lt _ (by decide)
    have hdm : q' = 4 * (q' / 4) + q' % 4 := (Nat.div_add_mod q' 4).symm
    rw [hdm]
    by_cases h : q' % 4 = 3 ∨ q' % 4 = c
    · exact sub_okAt_in hc hmod h hq
    · exact sub_okAt_half hS hc (by omega) (by omega) hq
  exact ⟨fun q' hq' => ⟨key 0 (by decide) q' hq', key 1 (by decide) q' hq',
    key 2 (by decide) q' hq'⟩, fun e he => sub_sideOK hS he⟩

end SideTables

end Quantum.Stabilizer.ColorSurface
