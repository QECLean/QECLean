module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.LowerBound
public import QEC.Stabilizer.Framework.ColorSurface.Star

/-!
# Colored triangulations from tables

A concrete color code is given by tables on natural numbers: the triangles are
`0, …, n − 1`, the vertices `0, …, nv − 1`, and `nb c q`, `vtx c q`, `col f`
are functions `ℕ → ℕ` (in an instance: lookups in a packed numeral). This file
turns such tables into a `ColorTriangulation` once a finite list of local
conditions holds (`Tables.Valid`), and provides the loops used to check such
conditions in the kernel:

* `allBelow n p`: `p i` for all `i < n`, by binary splitting, so that the
  kernel's recursion depth stays logarithmic (`allBelow_spec`,
  `forall_lt_of_allBelow`);
* `xorBelow n g`: the XOR of `g i` over `i < n`, likewise (`testBit_xorBelow`).

The link condition of a triangulation is certified by a rank on the triangles
around each vertex that decreases, across a side through the vertex, down to
a chosen representative triangle (`Tables.OKAt`).
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators

/-! ## Loops with logarithmic recursion depth -/

/-- `p i` for all `i < n` in the block `[lo, lo + 2 ^ k)`. -/
def allUpTo (n : ℕ) (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, lo => Nat.ble n lo || p lo
  | k + 1, lo => Nat.ble n lo || (allUpTo n p k lo && allUpTo n p k (lo + 2 ^ k))

theorem allUpTo_spec {n : ℕ} {p : ℕ → Bool} :
    ∀ {k lo : ℕ}, allUpTo n p k lo = true → ∀ i, lo ≤ i → i < lo + 2 ^ k → i < n → p i = true
  | 0, lo, h, i, h1, h2, h3 => by
    have hi : i = lo := by omega
    subst hi
    rw [allUpTo, Bool.or_eq_true, Nat.ble_eq] at h
    exact h.resolve_left (by omega)
  | k + 1, lo, h, i, h1, h2, h3 => by
    rw [allUpTo, Bool.or_eq_true, Nat.ble_eq, Bool.and_eq_true] at h
    obtain ⟨ha, hb⟩ := h.resolve_left (by omega)
    rw [pow_succ] at h2
    by_cases hi : i < lo + 2 ^ k
    · exact allUpTo_spec ha i h1 hi h3
    · exact allUpTo_spec hb i (by omega) (by omega) h3

/-- `p i` for all `i < n` (for `n ≤ 2 ^ 32`). -/
def allBelow (n : ℕ) (p : ℕ → Bool) : Bool := Nat.ble n (2 ^ 32) && allUpTo n p 32 0

theorem allBelow_spec {n : ℕ} {p : ℕ → Bool} (h : allBelow n p = true) (i : ℕ) (hi : i < n) :
    p i = true := by
  rw [allBelow, Bool.and_eq_true, Nat.ble_eq] at h
  exact allUpTo_spec h.2 i (Nat.zero_le _) (by omega) hi

/-- The form used for decidable conditions. -/
theorem forall_lt_of_allBelow {n : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : allBelow n (fun i => decide (P i)) = true) : ∀ i < n, P i :=
  fun i hi => of_decide_eq_true (allBelow_spec h i hi)

/-- `p i` for all `lo ≤ i < hi` in the block `[base, base + 2 ^ k)`. Blocks
outside the range are skipped without being entered. -/
def allRange (lo hi : ℕ) (p : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, base => Nat.blt base lo || Nat.ble hi base || p base
  | k + 1, base => Nat.ble hi base || Nat.ble (base + 2 ^ (k + 1)) lo ||
      (allRange lo hi p k base && allRange lo hi p k (base + 2 ^ k))

theorem allRange_spec {lo hi : ℕ} {p : ℕ → Bool} :
    ∀ {k base : ℕ}, allRange lo hi p k base = true →
      ∀ i, base ≤ i → i < base + 2 ^ k → lo ≤ i → i < hi → p i = true
  | 0, base, h, i, h1, h2, h3, h4 => by
    have hi' : i = base := by omega
    subst hi'
    rw [allRange, Bool.or_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.ble_eq] at h
    rcases h with (h | h) | h
    · omega
    · omega
    · exact h
  | k + 1, base, h, i, h1, h2, h3, h4 => by
    rw [allRange, Bool.or_eq_true, Bool.or_eq_true, Nat.ble_eq, Nat.ble_eq,
      Bool.and_eq_true] at h
    rcases h with (h | h) | ⟨ha, hb⟩
    · omega
    · omega
    · rw [pow_succ] at h2
      by_cases hlt : i < base + 2 ^ k
      · exact allRange_spec ha i h1 hlt h3 h4
      · exact allRange_spec hb i (by omega) (by omega) h3 h4

/-- `p i` for all `lo ≤ i < hi` (for `hi ≤ 2 ^ 32`). Long checks are cut into
consecutive ranges, one kernel-checked theorem each. -/
def allIn (lo hi : ℕ) (p : ℕ → Bool) : Bool := Nat.ble hi (2 ^ 32) && allRange lo hi p 32 0

theorem forall_of_allIn {lo hi : ℕ} {P : ℕ → Prop} [DecidablePred P]
    (h : allIn lo hi (fun i => decide (P i)) = true) : ∀ i, lo ≤ i → i < hi → P i := by
  rw [allIn, Bool.and_eq_true, Nat.ble_eq] at h
  exact fun i h1 h2 =>
    of_decide_eq_true (allRange_spec h.2 i (Nat.zero_le _) (by omega) h1 h2)

/-- Two consecutive ranges. -/
theorem seg_join {P : ℕ → Prop} {a b c : ℕ} (h1 : ∀ i, a ≤ i → i < b → P i)
    (h2 : ∀ i, b ≤ i → i < c → P i) : ∀ i, a ≤ i → i < c → P i := fun i ha hc =>
  (Nat.lt_or_ge i b).elim (h1 i ha) fun hb => h2 i hb hc

/-- A range starting at zero covers everything below its end. -/
theorem forall_lt_of_seg {P : ℕ → Prop} {n : ℕ} (h : ∀ i, 0 ≤ i → i < n → P i) :
    ∀ i < n, P i := fun i hi => h i (Nat.zero_le _) hi

/-- The OR of the bits `idx p, …, idx (p + k - 1)`: a number stored as the list
of its set bits. -/
def sparseOr (idx : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | k + 1, p, acc => sparseOr idx k (Nat.succ p) (Nat.lor acc (Nat.shiftLeft 1 (idx p)))

/-- A bit of an XOR over a list is the sum of that bit over the list. -/
theorem ite_testBit_foldr_xor (h : ℕ → ℕ) (i : ℕ) (L : List ℕ) :
    ((if (L.foldr (fun q acc => Nat.xor acc (h q)) 0).testBit i then 1 else 0 : ZMod 2)) =
      (L.map fun q => (if (h q).testBit i then 1 else 0 : ZMod 2)).sum := by
  have hb : ∀ a b : Bool, ((if (a ^^ b) then 1 else 0 : ZMod 2)) =
      (if a then 1 else 0) + if b then 1 else 0 := by decide
  induction L with
  | nil => simp
  | cons q L ih =>
    rw [List.map_cons, List.sum_cons, ← ih, List.foldr_cons]
    change (if (List.foldr (fun q acc => Nat.xor acc (h q)) 0 L ^^^ h q).testBit i then 1 else 0 :
      ZMod 2) = _
    rw [Nat.testBit_xor, hb, add_comm]

/-- The XOR of `g i` over the `i < n` in the block `[lo, lo + 2 ^ k)`. -/
def xorUpTo (n : ℕ) (g : ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, lo => if Nat.ble n lo then 0 else g lo
  | k + 1, lo => if Nat.ble n lo then 0 else Nat.xor (xorUpTo n g k lo) (xorUpTo n g k (lo + 2 ^ k))

/-- A bit of a blockwise XOR is the sum of that bit over the block. -/
theorem testBit_xorUpTo (n : ℕ) (g : ℕ → ℕ) (j : ℕ) : ∀ k lo,
    ((if (xorUpTo n g k lo).testBit j then 1 else 0 : ZMod 2)) =
      ∑ i ∈ (Finset.Ico lo (lo + 2 ^ k)).filter (· < n), if (g i).testBit j then 1 else 0
  | 0, lo => by
    rw [xorUpTo]
    by_cases h : n ≤ lo
    · rw [ite_eq_left (Nat.ble_eq_true_of_le h), Finset.sum_eq_zero]
      · simp
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi
        omega
    · have hb : ¬ Nat.ble n lo = true := fun hb => h (Nat.le_of_ble_eq_true hb)
      rw [ite_eq_right hb]
      have : (Finset.Ico lo (lo + 2 ^ 0)).filter (· < n) = {lo} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_singleton]
        omega
      rw [this, Finset.sum_singleton]
  | k + 1, lo => by
    have hx : ∀ a b : Bool, ((if (a ^^ b) then 1 else 0 : ZMod 2)) =
        (if a then 1 else 0) + if b then 1 else 0 := by decide
    rw [xorUpTo]
    by_cases h : n ≤ lo
    · rw [ite_eq_left (Nat.ble_eq_true_of_le h), Finset.sum_eq_zero]
      · simp
      · intro i hi
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi
        omega
    · have hb : ¬ Nat.ble n lo = true := fun hb => h (Nat.le_of_ble_eq_true hb)
      rw [ite_eq_right hb]
      change (if (xorUpTo n g k lo ^^^ xorUpTo n g k (lo + 2 ^ k)).testBit j then 1 else 0 :
        ZMod 2) = _
      rw [Nat.testBit_xor, hx, testBit_xorUpTo n g j k lo, testBit_xorUpTo n g j k (lo + 2 ^ k),
        ← Finset.sum_union]
      · refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, pow_succ]
        omega
      · rw [Finset.disjoint_left]
        intro i hi hi'
        simp only [Finset.mem_filter, Finset.mem_Ico] at hi hi'
        omega

/-- The XOR of `g i` over `i < n` (for `n ≤ 2 ^ 32`). -/
def xorBelow (n : ℕ) (g : ℕ → ℕ) : ℕ := xorUpTo n g 32 0

/-- A bit of `xorBelow` is the sum of that bit over `i < n`. -/
theorem testBit_xorBelow {n : ℕ} (hn : n ≤ 2 ^ 32) (g : ℕ → ℕ) (j : ℕ) :
    ((if (xorBelow n g).testBit j then 1 else 0 : ZMod 2)) =
      ∑ i ∈ Finset.range n, if (g i).testBit j then 1 else 0 := by
  rw [xorBelow, testBit_xorUpTo]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
  omega

/-- A number assembled from 368-bit pieces (92 hexadecimal digits), least
significant first. Large tables are written this way to respect the line
limit. -/
def packChunks : List ℕ → ℕ
  | [] => 0
  | c :: cs => Nat.lor c (Nat.shiftLeft (packChunks cs) 368)

/-- The numbers of set bits of the numbers below `256`, in 4-bit entries. -/
def pop8Tab : ℕ := packChunks [
    0x54435443433254434332433232216554544354434332544343324332322154434332433232214332322132212110,
    0x65545443655454435443433265545443544343325443433243323221766565546554544365545443544343326554,
    0x877676657665655476656554655454437665655465545443655454435443433276656554]

/-- The number of set bits of a number below `256`. -/
def pop8 (x : ℕ) : ℕ := Nat.land (Nat.shiftRight pop8Tab (Nat.mul 4 x)) 15

/-- The number of set bits of a number below `2 ^ 32`. -/
def pop32 (x : ℕ) : ℕ :=
  Nat.add (Nat.add (pop8 (Nat.land x 255)) (pop8 (Nat.land (Nat.shiftRight x 8) 255)))
    (Nat.add (pop8 (Nat.land (Nat.shiftRight x 16) 255))
      (pop8 (Nat.land (Nat.shiftRight x 24) 255)))

/-- The rank of the position `r < 32` in a block of a set of numbers: the
block `w` is the 32 bits of its members, and above them the number of members
of the earlier blocks. A set is stored this way in place of the table of the
ranks of its members. -/
def rankAt (w r : ℕ) : ℕ :=
  Nat.add (Nat.shiftRight w 32)
    (pop32 (Nat.land (Nat.land w 4294967295) (Nat.pred (Nat.shiftLeft 1 r))))

/-- One more than the rank of the position `r < 32` in a block of a set of
numbers if it is a member (see `rankAt`), and zero if not. -/
def rankSlot (w r : ℕ) : ℕ :=
  bif Nat.beq (Nat.land (Nat.shiftRight w r) 1) 0 then 0 else Nat.succ (rankAt w r)

/-! ## Tables -/

/-- A colored triangulation as tables on natural numbers, with a certificate
for the link condition. -/
structure Tables where
  /-- The number of triangles. -/
  n : ℕ
  /-- The number of vertices. -/
  nv : ℕ
  /-- `nb c q`: the triangle across the side of `q` opposite its vertex of color
  `c`. -/
  nb : ℕ → ℕ → ℕ
  /-- `vtx c q`: the vertex of color `c` of `q`. -/
  vtx : ℕ → ℕ → ℕ
  /-- The color of a vertex. -/
  col : ℕ → ℕ
  /-- `lrep f`: a chosen triangle around the vertex `f`. -/
  lrep : ℕ → ℕ
  /-- `lrank c q`: the number of steps from `q` to the chosen triangle around
  its vertex of color `c`. -/
  lrank : ℕ → ℕ → ℕ

namespace Tables

variable (D : Tables)

/-- The local conditions at the triangle `q` for the color `c`. -/
def OKAt (c q : ℕ) : Prop :=
  D.nb c q < D.n ∧ D.nb c (D.nb c q) = q ∧ D.nb c q ≠ q ∧ D.vtx c q < D.nv ∧
    D.col (D.vtx c q) = c ∧ (∀ a < 3, a ≠ c → D.vtx a (D.nb c q) = D.vtx a q) ∧
    (D.lrep (D.vtx c q) = q ∨ ∃ a < 3, a ≠ c ∧ D.lrank c (D.nb a q) < D.lrank c q)

instance (c q : ℕ) : Decidable (D.OKAt c q) := by
  unfold OKAt
  infer_instance

/-- The tables describe a colored triangulation. -/
def Valid : Prop := ∀ q < D.n, D.OKAt 0 q ∧ D.OKAt 1 q ∧ D.OKAt 2 q

/-- The Boolean check of `Valid`. -/
def check : Bool := allBelow D.n fun q => decide (D.OKAt 0 q ∧ D.OKAt 1 q ∧ D.OKAt 2 q)

theorem valid_of_check (h : D.check = true) : D.Valid := forall_lt_of_allBelow h

/-- The Boolean check of the conditions of `Valid` on a range of triangles. -/
def checkIn (lo hi : ℕ) : Bool :=
  allIn lo hi fun q => decide (D.OKAt 0 q ∧ D.OKAt 1 q ∧ D.OKAt 2 q)

theorem ok_of_checkIn {lo hi : ℕ} (h : D.checkIn lo hi = true) :
    ∀ q, lo ≤ q → q < hi → D.OKAt 0 q ∧ D.OKAt 1 q ∧ D.OKAt 2 q := forall_of_allIn h

variable {D}

/-- The local conditions hold for every color. -/
theorem Valid.at (h : D.Valid) (q : ℕ) (hq : q < D.n) (c : ℕ) (hc : c < 3) : D.OKAt c q := by
  obtain ⟨h0, h1, h2⟩ := h q hq
  interval_cases c
  · exact h0
  · exact h1
  · exact h2

/-- The colored triangulation of valid tables. -/
@[implicit_reducible]
def toTriangulation (h : D.Valid) : ColorTriangulation where
  Q := Fin D.n
  V := Fin D.nv
  decEqQ := inferInstance
  decEqV := inferInstance
  finQ := inferInstance
  finV := inferInstance
  nb c q := ⟨D.nb c q, (h.at q q.2 c c.2).1⟩
  vtx c q := ⟨D.vtx c q, (h.at q q.2 c c.2).2.2.2.1⟩
  col f := ⟨D.col f % 3, Nat.mod_lt _ (by decide)⟩
  nb_nb c q := Fin.ext (h.at q q.2 c c.2).2.1
  nb_ne c q hq := (h.at q q.2 c c.2).2.2.1 (congrArg Fin.val hq)
  col_vtx c q := Fin.ext (by
    change D.col (D.vtx c q) % 3 = c
    rw [(h.at q q.2 c c.2).2.2.2.2.1, Nat.mod_eq_of_lt c.2])
  vtx_nb a c hac q := Fin.ext
    ((h.at q q.2 c c.2).2.2.2.2.2.1 a a.2 fun h' => hac (Fin.ext h'))
  link_connected c q q' hqq := by
    -- every triangle is joined to the chosen triangle around its vertex
    have reach : ∀ m (q : Fin D.n), D.lrank c q = m →
        ∃ r : Fin D.n, r.val = D.lrep (D.vtx c q) ∧
          Relation.ReflTransGen (fun x y : Fin D.n => ∃ a : Fin 3, a ≠ c ∧
            y = ⟨D.nb a x, (h.at x x.2 a a.2).1⟩) q r := by
      intro m
      induction m using Nat.strong_induction_on with
      | _ m ih =>
        intro q hm
        rcases (h.at q q.2 c c.2).2.2.2.2.2.2 with hrep | ⟨a, ha, hac, hlt⟩
        · exact ⟨q, hrep.symm, Relation.ReflTransGen.refl⟩
        · obtain ⟨r, hr, hpath⟩ := ih _ (hm ▸ hlt) ⟨D.nb a q, (h.at q q.2 a ha).1⟩ rfl
          refine ⟨r, ?_, Relation.ReflTransGen.head
            ⟨⟨a, ha⟩, fun h' => hac (congrArg Fin.val h'), rfl⟩ hpath⟩
          rw [hr]
          exact congrArg D.lrep ((h.at q q.2 a ha).2.2.2.2.2.1 c c.2 fun h' => hac h'.symm)
    obtain ⟨r, hr, hpath⟩ := reach _ q rfl
    obtain ⟨r', hr', hpath'⟩ := reach _ q' rfl
    have hvv : D.vtx c q = D.vtx c q' := congrArg Fin.val hqq
    have hrr : r = r' := Fin.ext (by rw [hr, hr', hvv])
    have hback : ∀ x y : Fin D.n, Relation.ReflTransGen (fun x y : Fin D.n => ∃ a : Fin 3,
        a ≠ c ∧ y = ⟨D.nb a x, (h.at x x.2 a a.2).1⟩) x y →
        Relation.ReflTransGen (fun x y : Fin D.n => ∃ a : Fin 3,
          a ≠ c ∧ y = ⟨D.nb a x, (h.at x x.2 a a.2).1⟩) y x := by
      intro x y hxy
      induction hxy with
      | refl => exact Relation.ReflTransGen.refl
      | tail _ hstep ih =>
        obtain ⟨a, ha, rfl⟩ := hstep
        exact Relation.ReflTransGen.head ⟨a, ha, Fin.ext (h.at _ (Fin.is_lt _) a a.2).2.1.symm⟩ ih
    exact hpath.trans (hback _ _ (hrr ▸ hpath'))
  numQubits := D.n
  qubitEquiv := Equiv.refl _

variable (D) in
/-- The walk around a vertex on the tables: see `ColorTriangulation.rotList`. -/
def rotListN (a b : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | k + 1, r => r :: rotListN b a k (D.nb a r)

variable (D) in
/-- The end of the walk around a vertex on the tables: see
`ColorTriangulation.rotEnd`. -/
def rotEndN (a b : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | k + 1, r => rotEndN b a k (D.nb a r)

theorem map_val_rotList (h : D.Valid) (a b : Fin 3) (k : ℕ) (r : Fin D.n) :
    ((toTriangulation h).rotList a b k r).map Fin.val = D.rotListN a b k r := by
  induction k generalizing a b r with
  | zero => rfl
  | succ k ih =>
    rw [ColorTriangulation.rotList, List.map_cons, ih, rotListN]
    rfl

theorem val_rotEnd (h : D.Valid) (a b : Fin 3) (k : ℕ) (r : Fin D.n) :
    ((toTriangulation h).rotEnd a b k r).val = D.rotEndN a b k r := by
  induction k generalizing a b r with
  | zero => rfl
  | succ k ih =>
    rw [ColorTriangulation.rotEnd, ih, rotEndN]
    rfl

@[simp] theorem toTriangulation_nb_val (h : D.Valid) (c : Fin 3) (q : Fin D.n) :
    ((toTriangulation h).nb c q).val = D.nb c q := rfl

@[simp] theorem toTriangulation_vtx_val (h : D.Valid) (c : Fin 3) (q : Fin D.n) :
    ((toTriangulation h).vtx c q).val = D.vtx c q := rfl

end Tables

end Quantum.Stabilizer.ColorSurface
