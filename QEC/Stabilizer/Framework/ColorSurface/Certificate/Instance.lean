module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorTablesSound
public import QEC.Stabilizer.Framework.ColorSurface.Certificate.ColorSym

/-!
# The distance of a table color code from certificates

`Tables.hasCodeDistance` assembles the distance `d` of the color code of a
table triangulation from

* valid certificates `K₁`, `K₂` for two different colors, both excluding the
  weights up to `d - 2` (`ColorTables.lt_chainWeight`);
* the fact that every zero-syndrome chain has even weight;
* a list `X` of `d` triangles with zero syndrome, and a list `Z` with zero
  syndrome meeting `X` in an odd number of triangles: then `X` is a logical
  operator that anticommutes with the logical operator `Z`, so it is not a
  stabilizer. This upper bound uses none of the restriction theory.

The syndrome of a list of triangles is computed as a bit mask over the
vertices (`Tables.synMask`).
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological StabilizerGroup

namespace Tables

variable (D : Tables)

/-- The chain of triangles listed in `X`. -/
def listChain (X : List ℕ) : Fin D.n → ZMod 2 := fun q => if q.val ∈ X then 1 else 0

/-- The syndrome of a list of triangles, as a bit mask over the vertices. -/
def synMask (X : List ℕ) : ℕ :=
  X.foldr (fun q acc => Nat.xor (Nat.xor (Nat.xor acc (Nat.shiftLeft 1 (D.vtx 0 q)))
    (Nat.shiftLeft 1 (D.vtx 1 q))) (Nat.shiftLeft 1 (D.vtx 2 q))) 0

/-- A bit of the syndrome mask counts the listed triangles at that vertex. -/
theorem testBit_synMask (X : List ℕ) (f : ℕ) :
    ((if (D.synMask X).testBit f then 1 else 0 : ZMod 2)) =
      (X.map fun q => ((if D.vtx 0 q = f then 1 else 0) + (if D.vtx 1 q = f then 1 else 0) +
        if D.vtx 2 q = f then 1 else 0 : ZMod 2)).sum := by
  have hb : ∀ a b : Bool, ((if (a ^^ b) then 1 else 0 : ZMod 2)) =
      (if a then 1 else 0) + if b then 1 else 0 := by decide
  have hone : ∀ a : ℕ, (Nat.shiftLeft 1 a).testBit f = decide (a = f) := fun a => by
    change (1 <<< a).testBit f = _
    rw [Nat.one_shiftLeft, Nat.testBit_two_pow]
  induction X with
  | nil => simp [synMask]
  | cons q X ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    change (if (D.synMask X ^^^ Nat.shiftLeft 1 (D.vtx 0 q) ^^^ Nat.shiftLeft 1 (D.vtx 1 q) ^^^
      Nat.shiftLeft 1 (D.vtx 2 q)).testBit f then 1 else 0 : ZMod 2) = _
    rw [Nat.testBit_xor, hb, Nat.testBit_xor, hb, Nat.testBit_xor, hb, hone, hone, hone]
    simp only [decide_eq_true_eq]
    ring

variable {D}

/-- A sum over the triangles weighted by the chain of a list is a sum over
the list. -/
theorem sum_listChain {M : Type*} [AddCommMonoid M] {X : List ℕ} (hX : X.Nodup)
    (hXn : ∀ q ∈ X, q < D.n) (g : ℕ → M) :
    ∑ q : Fin D.n, (if q.val ∈ X then g q.val else 0) = (X.map g).sum := by
  rw [Fin.sum_univ_eq_sum_range (fun m => if m ∈ X then g m else 0), ← List.sum_toFinset g hX,
    ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ => rfl
  ext m
  simp only [Finset.mem_filter, Finset.mem_range, List.mem_toFinset]
  exact ⟨fun h => h.2, fun h => ⟨hXn m h, h⟩⟩

/-- A list of triangles with zero syndrome mask is a zero-syndrome chain. -/
theorem listChain_mem_cycles (hD : D.Valid) {X : List ℕ} (hX : X.Nodup)
    (hXn : ∀ q ∈ X, q < D.n) (hs : D.synMask X = 0) :
    D.listChain X ∈ (toTriangulation hD).homologicalCode.cycles := by
  rw [ColorTriangulation.cycles_eq, LinearMap.mem_ker]
  funext f
  have hterm : ∀ q : Fin D.n, (toTriangulation hD).check f q * D.listChain X q =
      if q.val ∈ X then ((if D.vtx 0 q.val = f.val then 1 else 0) +
        (if D.vtx 1 q.val = f.val then 1 else 0) +
        if D.vtx 2 q.val = f.val then 1 else 0 : ZMod 2) else 0 := by
    intro q
    rw [ColorTriangulation.check_eq_sum, Fin.sum_univ_three]
    have hv : ∀ c : Fin 3, ((toTriangulation hD).vtx c q = f) ↔ D.vtx c q.val = f.val :=
      fun c => ⟨fun h => congrArg Fin.val h, fun h => Fin.ext h⟩
    simp only [hv, listChain]
    by_cases hq : q.val ∈ X <;> simp [hq]
  rw [SelfDual.syndrome_apply]
  simp_rw [hterm]
  refine (sum_listChain hX hXn (fun m => ((if D.vtx 0 m = f.val then 1 else 0) +
    (if D.vtx 1 m = f.val then 1 else 0) + if D.vtx 2 m = f.val then 1 else 0 : ZMod 2))).trans ?_
  rw [← testBit_synMask, hs]
  simp

/-- The weight of the chain of a list is its length. -/
theorem chainWeight_listChain (hD : D.Valid) {X : List ℕ} (hX : X.Nodup)
    (hXn : ∀ q ∈ X, q < D.n) :
    (toTriangulation hD).homologicalCode.chainWeight (D.listChain X) = X.length := by
  rw [HomologicalCode.chainWeight, HomologicalCode.chainSupport, Finset.card_filter]
  have : ∀ q : Fin D.n, (if D.listChain X q ≠ 0 then 1 else 0 : ℕ) =
      if q.val ∈ X then 1 else 0 := fun q => by
    unfold listChain
    split_ifs <;> simp_all
  simp_rw [this]
  exact (sum_listChain hX hXn (fun _ => 1)).trans (by simp)

/-- Two lists of triangles meeting in an odd number of triangles pair to
one. -/
theorem sum_listChain_mul {X Z : List ℕ} (hZ : Z.Nodup) (hZn : ∀ q ∈ Z, q < D.n)
    (hXZ : (Z.filter (· ∈ X)).length % 2 = 1) :
    ∑ q : Fin D.n, D.listChain Z q * D.listChain X q = 1 := by
  have : ∀ q : Fin D.n, D.listChain Z q * D.listChain X q =
      if q.val ∈ Z then (if q.val ∈ X then 1 else 0 : ZMod 2) else 0 := fun q => by
    unfold listChain
    split_ifs <;> simp
  simp_rw [this]
  refine (sum_listChain hZ hZn (fun q => (if q ∈ X then 1 else 0 : ZMod 2))).trans ?_
  have hcount : ∀ L : List ℕ, (L.map fun q => (if q ∈ X then 1 else 0 : ZMod 2)).sum =
      ((L.filter (· ∈ X)).length : ZMod 2) := by
    intro L
    induction L with
    | nil => simp
    | cons q L ih =>
      rw [List.map_cons, List.sum_cons, ih, List.filter_cons]
      by_cases h : q ∈ X <;> simp [h, add_comm]
  rw [hcount, (ZMod.natCast_eq_one_iff_odd).2 (Nat.odd_iff.2 hXZ)]

/-- The lower bound of one color certificate, for an even distance. -/
theorem le_chainWeight_of_colorTables (hD : D.Valid) {Y : SymTables} (hY : Y.Valid D)
    {K : ColorTables} (hK : K.Valid hD Y.per) {d : ℕ} (hd : K.lim + 2 = d) (hde : Even d)
    (x : Fin D.n → ZMod 2) (hx : x ∈ (toTriangulation hD).homologicalCode.cycles)
    (hnb : x ∉ (toTriangulation hD).resBoundaries ⟨K.c, hK.graph.hc⟩) :
    d ≤ (toTriangulation hD).homologicalCode.chainWeight x := by
  have h1 : K.lim < (toTriangulation hD).homologicalCode.chainWeight x :=
    ColorTables.lt_chainWeight hD hY hK x hx hnb
  obtain ⟨k, hk⟩ := (toTriangulation hD).even_chainWeight_of_mem_cycles hx
  obtain ⟨j, hj⟩ := hde
  omega

/-- **The distance of a table color code from lower bounds for two colors**, a
zero-syndrome list of `d` triangles and a zero-syndrome list meeting it
oddly. -/
theorem hasCodeDistance_of_lower (hD : D.Valid) {a b : Fin 3} (hab : a ≠ b) {d : ℕ}
    (ha : ∀ x ∈ (toTriangulation hD).homologicalCode.cycles,
      x ∉ (toTriangulation hD).resBoundaries a →
      d ≤ (toTriangulation hD).homologicalCode.chainWeight x)
    (hb : ∀ x ∈ (toTriangulation hD).homologicalCode.cycles,
      x ∉ (toTriangulation hD).resBoundaries b →
      d ≤ (toTriangulation hD).homologicalCode.chainWeight x) {X Z : List ℕ}
    (hX : X.Nodup) (hXn : ∀ q ∈ X, q < D.n) (hXs : D.synMask X = 0) (hXl : X.length = d)
    (hZ : Z.Nodup) (hZn : ∀ q ∈ Z, q < D.n) (hZs : D.synMask Z = 0)
    (hXZ : (Z.filter (· ∈ X)).length % 2 = 1) :
    HasCodeDistance (toTriangulation hD).stabilizerCode d := by
  set T := toTriangulation hD
  have hXc := listChain_mem_cycles hD hX hXn hXs
  have hZc := listChain_mem_cycles hD hZ hZn hZs
  refine T.hasCodeDistance_of_isLeast
    ⟨⟨D.listChain X, hXc, ?_, (chainWeight_listChain hD hX hXn).trans hXl⟩, ?_⟩
  · refine HomologicalCode.not_mem_boundaries_of_dual_witness (X := T.homologicalCode)
      (w := D.listChain Z) ?_ (sum_listChain_mul hZ hZn hXZ)
    have : D.listChain Z ∈ T.homologicalCode.dualCycles := by
      rw [ColorTriangulation.dualCycles_eq_cycles]
      exact hZc
    exact LinearMap.mem_ker.1 this
  · rintro w ⟨x, hx, hnb, rfl⟩
    exact T.le_chainWeight_of_two_colors hab ha hb x hx hnb

/-- **The distance of a table color code.** Certificates for two colors
excluding every weight up to `d - 2`, a zero-syndrome list of `d` triangles and
a zero-syndrome list meeting it oddly give the distance `d`. -/
theorem hasCodeDistance (hD : D.Valid) {Y : SymTables} (hY : Y.Valid D) {K₁ K₂ : ColorTables}
    (h₁ : K₁.Valid hD Y.per) (h₂ : K₂.Valid hD Y.per) (hc : K₁.c ≠ K₂.c) {d : ℕ}
    (hd₁ : K₁.lim + 2 = d) (hd₂ : K₂.lim + 2 = d) (hde : Even d) {X Z : List ℕ}
    (hX : X.Nodup) (hXn : ∀ q ∈ X, q < D.n) (hXs : D.synMask X = 0) (hXl : X.length = d)
    (hZ : Z.Nodup) (hZn : ∀ q ∈ Z, q < D.n) (hZs : D.synMask Z = 0)
    (hXZ : (Z.filter (· ∈ X)).length % 2 = 1) :
    HasCodeDistance (toTriangulation hD).stabilizerCode d :=
  hasCodeDistance_of_lower hD (a := ⟨K₁.c, h₁.graph.hc⟩) (b := ⟨K₂.c, h₂.graph.hc⟩)
    (fun h => hc (congrArg Fin.val h))
    (le_chainWeight_of_colorTables hD hY h₁ hd₁ hde)
    (le_chainWeight_of_colorTables hD hY h₂ hd₂ hde) hX hXn hXs hXl hZ hZn hZs hXZ

/-- **The distance of a table color code with a symmetry of the colors.** One
color certificate excluding every weight up to `d - 2` and a symmetry of the
triangulation that moves its color give the bound for two colors. -/
theorem hasCodeDistance_of_colorSym (hD : D.Valid) {Y : SymTables} (hY : Y.Valid D)
    {K : ColorTables} (hK : K.Valid hD Y.per) {S : ColorSymTables} (hS : S.Valid D)
    (hc : S.perm K.c ≠ K.c) {d : ℕ} (hd : K.lim + 2 = d) (hde : Even d) {X Z : List ℕ}
    (hX : X.Nodup) (hXn : ∀ q ∈ X, q < D.n) (hXs : D.synMask X = 0) (hXl : X.length = d)
    (hZ : Z.Nodup) (hZn : ∀ q ∈ Z, q < D.n) (hZs : D.synMask Z = 0)
    (hXZ : (Z.filter (· ∈ X)).length % 2 = 1) :
    HasCodeDistance (toTriangulation hD).stabilizerCode d :=
  hasCodeDistance_of_lower hD (a := ⟨K.c, hK.graph.hc⟩)
    (b := ⟨S.perm K.c, (hS.perm K.c hK.graph.hc).1⟩) (fun h => hc (congrArg Fin.val h).symm)
    (le_chainWeight_of_colorTables hD hY hK hd hde)
    (S.le_chainWeight hD hS hK.graph.hc (le_chainWeight_of_colorTables hD hY hK hd hde))
    hX hXn hXs hXl hZ hZn hZs hXZ

end Tables

end Quantum.Stabilizer.ColorSurface
