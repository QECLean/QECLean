module

public import QEC.Stabilizer.Framework.ColorSurface.Restriction

/-!
# Two restrictions decide triviality, and the distance of a color code

## The stabilizer criterion

A chain `x` of triangles is a combination of checks iff its restrictions to
two colors `a ≠ b` are boundaries of the restricted lattices `R_a` and `R_b`
(`boundaries_eq_resBoundaries_inf`). The proof peels the checks off color by
color: after removing checks of color `a` the chain is `nb a`-invariant, after
removing checks of color `b` it is also `nb b`-invariant, and a chain invariant
under both is constant around every vertex of the third color
(`sym_inf_sym_le_chk`, the one place where `link_connected` is used).

## Distances

The color code is self-dual, so its distance is the least weight of a
zero-syndrome chain that is not a combination of checks
(`hasCodeDistance_of_isLeast`). With the criterion:

* `le_chainWeight_of_two_colors`: a lower bound valid for the chains with
  nontrivial restriction to `a` and for those with nontrivial restriction to
  `b` is valid for every nontrivial logical operator;
* `hasCodeDistance_min`: with `D_c` the least weight of a zero-syndrome chain
  whose restriction to `c` is not a boundary, `d = min (D_a) (D_b)`;
* `le_chainWeight_of_restricted_systole`: `D_c` is at least the systole of the
  restricted lattice `R_c`, so `d` is at least the smaller of two restricted
  systoles (`le_weight_of_restricted_systoles`); the best choice of two colors
  gives the median of the three systoles.
* `string_mem_cycles`, `distance_le_chainWeight`: a cycle of the shrunk lattice
  `S_c`, taken with both darts of each of its edges, has zero syndrome; if it
  is not a combination of checks its weight bounds the distance from above.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological StabilizerGroup

namespace ColorTriangulation

variable (T : ColorTriangulation)

/-! ## The stabilizer criterion -/

/-- A chain that contains both darts or neither of every `a`-edge and of every
`b`-edge is constant around every vertex of the third color `c`, hence a
combination of checks of color `c`. -/
theorem sym_inf_sym_le_chk {a b c : Fin 3} (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b) :
    T.sym a ⊓ T.sym b ≤ T.chk c := by
  rintro x ⟨hxa, hxb⟩
  refine mem_chk_iff.2 fun q q' hq => ?_
  have hpath := T.link_connected c q q' hq
  clear hq
  induction hpath with
  | refl => rfl
  | tail _ hstep ih =>
    obtain ⟨a', ha', rfl⟩ := hstep
    rw [ih]
    obtain rfl | rfl := eq_or_eq_of_ne hac hbc hab ha'
    · exact (mem_sym_iff.1 hxa _).symm
    · exact (mem_sym_iff.1 hxb _).symm

/-- **Two colors suffice.** A chain of triangles is a combination of checks iff
its restrictions to two different colors are boundaries of the corresponding
restricted lattices. -/
theorem boundaries_eq_resBoundaries_inf {a b : Fin 3} (hab : a ≠ b) :
    T.homologicalCode.boundaries = T.resBoundaries a ⊓ T.resBoundaries b := by
  refine le_antisymm (le_inf (T.boundaries_le_resBoundaries a) (T.boundaries_le_resBoundaries b))
    ?_
  rintro x ⟨hxa, hxb⟩
  obtain ⟨c, hca, hcb⟩ := exists_ne_ne a b
  obtain ⟨ka, hka, sa, hsa, rfl⟩ := Submodule.mem_sup.1 hxa
  have hsa' : sa ∈ T.resBoundaries b :=
    (Submodule.add_mem_iff_right _ (le_sup_right (a := T.chk b) (T.chk_le_sym hab hka))).1 hxb
  obtain ⟨kb, hkb, sb, hsb, rfl⟩ := Submodule.mem_sup.1 hsa'
  have hsb' : sb ∈ T.sym a :=
    (Submodule.add_mem_iff_right _ (T.chk_le_sym hab.symm hkb)).1 hsa
  exact add_mem (T.chk_le_boundaries a hka) (add_mem (T.chk_le_boundaries b hkb)
    (T.chk_le_boundaries c (T.sym_inf_sym_le_chk hca.symm hcb.symm hab ⟨hsb', hsb⟩)))

/-- A chain that is not a combination of checks has a nontrivial restriction
to one of any two colors. -/
theorem not_mem_resBoundaries_or {a b : Fin 3} (hab : a ≠ b) {x : T.Q → ZMod 2}
    (hx : x ∉ T.homologicalCode.boundaries) :
    x ∉ T.resBoundaries a ∨ x ∉ T.resBoundaries b := by
  rw [T.boundaries_eq_resBoundaries_inf hab, Submodule.mem_inf] at hx
  exact not_and_or.1 hx

/-! ## The distance as a minimum over chains -/

/-- Every nontrivial logical operator of the color code, of any Pauli type,
has at least the weight of the lightest zero-syndrome chain that is not a
combination of checks. -/
theorem le_weight_of_le_chainWeight {W : ℕ}
    (h : ∀ x ∈ T.homologicalCode.cycles, x ∉ T.homologicalCode.boundaries →
      W ≤ T.homologicalCode.chainWeight x)
    (g : NQubitPauliGroupElement T.numQubits)
    (hg : IsNontrivialLogicalOperator g T.stabilizerCode.toStabilizerGroup) :
    W ≤ NQubitPauliGroupElement.weight g :=
  HomologicalCode.chainWeight_lower_bound_transfers T.homologicalCode W h
    (by rw [dualCycles_eq_cycles, dualBoundaries_eq_boundaries]; exact h) g hg

/-- A zero-syndrome chain that is not a combination of checks gives a
nontrivial logical operator of its weight. -/
theorem exists_logical_of_chain {x : T.Q → ZMod 2} (hx : x ∈ T.homologicalCode.cycles)
    (hnb : x ∉ T.homologicalCode.boundaries) :
    ∃ g, IsNontrivialLogicalOperator g T.stabilizerCode.toStabilizerGroup ∧
      NQubitPauliGroupElement.weight g = T.homologicalCode.chainWeight x :=
  ⟨T.homologicalCode.chainXOperator x,
    (HomologicalCode.chainXOperator_isNontrivialLogical_iff (X := T.homologicalCode) x).2
      ⟨hx, hnb⟩,
    HomologicalCode.weight_chainXOperator (X := T.homologicalCode) x⟩

/-- The distance of the color code is the least weight of a zero-syndrome
chain that is not a combination of checks. -/
theorem hasCodeDistance_of_isLeast {d : ℕ}
    (h : IsLeast {w | ∃ x ∈ T.homologicalCode.cycles, x ∉ T.homologicalCode.boundaries ∧
      T.homologicalCode.chainWeight x = w} d) :
    HasCodeDistance T.stabilizerCode d := by
  obtain ⟨x, hx, hnb, rfl⟩ := h.1
  obtain ⟨g, hg, hw⟩ := T.exists_logical_of_chain hx hnb
  exact ⟨hw ▸ hg.weight_pos,
    fun g' hg' _ => T.le_weight_of_le_chainWeight (fun y hy hyb => h.2 ⟨y, hy, hyb, rfl⟩) g' hg',
    g, hg, hw⟩

/-- The weight of a zero-syndrome chain that is not a combination of checks
bounds the distance from above. -/
theorem distance_le_chainWeight {d : ℕ} (hd : HasCodeDistance T.stabilizerCode d)
    {x : T.Q → ZMod 2} (hx : x ∈ T.homologicalCode.cycles)
    (hnb : x ∉ T.homologicalCode.boundaries) : d ≤ T.homologicalCode.chainWeight x := by
  obtain ⟨g, hg, hw⟩ := T.exists_logical_of_chain hx hnb
  exact hw ▸ hd.2.1 g hg hg.weight_pos

/-! ## Two colors -/

/-- A lower bound on the weight of the zero-syndrome chains with nontrivial
restriction to `a`, and of those with nontrivial restriction to `b`, holds for
every zero-syndrome chain that is not a combination of checks. -/
theorem le_chainWeight_of_two_colors {a b : Fin 3} (hab : a ≠ b) {W : ℕ}
    (ha : ∀ x ∈ T.homologicalCode.cycles, x ∉ T.resBoundaries a →
      W ≤ T.homologicalCode.chainWeight x)
    (hb : ∀ x ∈ T.homologicalCode.cycles, x ∉ T.resBoundaries b →
      W ≤ T.homologicalCode.chainWeight x)
    (x : T.Q → ZMod 2) (hx : x ∈ T.homologicalCode.cycles)
    (hnb : x ∉ T.homologicalCode.boundaries) : W ≤ T.homologicalCode.chainWeight x :=
  (T.not_mem_resBoundaries_or hab hnb).elim (ha x hx) (hb x hx)

/-- **The distance from two colors.** Let `D_c` be the least weight of a
zero-syndrome chain whose restriction to the color `c` is not a boundary of
the restricted lattice. For any two colors `a ≠ b` the distance of the color
code is `min D_a D_b`. -/
theorem hasCodeDistance_min {a b : Fin 3} (hab : a ≠ b) {Da Db : ℕ}
    (ha : IsLeast {w | ∃ x ∈ T.homologicalCode.cycles, x ∉ T.resBoundaries a ∧
      T.homologicalCode.chainWeight x = w} Da)
    (hb : IsLeast {w | ∃ x ∈ T.homologicalCode.cycles, x ∉ T.resBoundaries b ∧
      T.homologicalCode.chainWeight x = w} Db) :
    HasCodeDistance T.stabilizerCode (min Da Db) := by
  refine T.hasCodeDistance_of_isLeast ⟨?_, ?_⟩
  · obtain ⟨x, hx, hxa, hwx⟩ := ha.1
    obtain ⟨y, hy, hyb, hwy⟩ := hb.1
    rcases le_total Da Db with h | h
    · exact ⟨x, hx, fun hb' => hxa (T.boundaries_le_resBoundaries a hb'),
        hwx.trans (min_eq_left h).symm⟩
    · exact ⟨y, hy, fun hb' => hyb (T.boundaries_le_resBoundaries b hb'),
        hwy.trans (min_eq_right h).symm⟩
  · rintro w ⟨x, hx, hnb, rfl⟩
    exact T.le_chainWeight_of_two_colors hab
      (fun y hy hya => (min_le_left _ _).trans (ha.2 ⟨y, hy, hya, rfl⟩))
      (fun y hy hyb => (min_le_right _ _).trans (hb.2 ⟨y, hy, hyb, rfl⟩)) x hx hnb

/-! ## The restricted-systole lower bound -/

/-- A zero-syndrome chain whose restriction to `c` is not a boundary has at
least the weight of the shortest nontrivial cycle of the restricted lattice
`R_c`. -/
theorem le_chainWeight_of_restricted_systole {c : Fin 3} {s : ℕ}
    (hs : ∀ x ∈ T.resCycles c, x ∉ T.resBoundaries c → s ≤ T.resWeight c x)
    (x : T.Q → ZMod 2) (hx : x ∈ T.homologicalCode.cycles) (hnb : x ∉ T.resBoundaries c) :
    s ≤ T.homologicalCode.chainWeight x :=
  (hs x (T.cycles_le_resCycles c hx) hnb).trans (T.resWeight_le_chainWeight c x)

/-- **The restricted-systole bound.** If the nontrivial cycles of the
restricted lattices `R_a` and `R_b` of two colors have at least `s_a` and `s_b`
edges, every nontrivial logical operator has weight at least `min s_a s_b`. -/
theorem le_weight_of_restricted_systoles {a b : Fin 3} (hab : a ≠ b) {sa sb : ℕ}
    (ha : ∀ x ∈ T.resCycles a, x ∉ T.resBoundaries a → sa ≤ T.resWeight a x)
    (hb : ∀ x ∈ T.resCycles b, x ∉ T.resBoundaries b → sb ≤ T.resWeight b x)
    (g : NQubitPauliGroupElement T.numQubits)
    (hg : IsNontrivialLogicalOperator g T.stabilizerCode.toStabilizerGroup) :
    min sa sb ≤ NQubitPauliGroupElement.weight g :=
  T.le_weight_of_le_chainWeight (T.le_chainWeight_of_two_colors hab
    (fun x hx hxa => (min_le_left _ _).trans (T.le_chainWeight_of_restricted_systole ha x hx hxa))
    (fun x hx hxb => (min_le_right _ _).trans
      (T.le_chainWeight_of_restricted_systole hb x hx hxb))) g hg

/-! ## Strings -/

/-- **Strings are codewords.** A chain that contains both darts or neither of
every `c`-edge, with an even number of darts at every vertex of color `c`,
has zero syndrome: it is a cycle of the shrunk lattice `S_c` taken with both
darts of each edge. -/
theorem string_mem_cycles {c : Fin 3} {x : T.Q → ZMod 2} (hx : x ∈ T.sym c)
    (hc : T.push c x = 0) : x ∈ T.homologicalCode.cycles :=
  (mem_cycles_iff c).2 ⟨fun _ ha => LinearMap.mem_ker.1 (T.sym_le_ker_push ha hx), hc⟩

/-- A string has no restriction to its own color, and weight twice its number
of edges. -/
theorem chainWeight_eq_fullWeight_of_mem_sym {c : Fin 3} {x : T.Q → ZMod 2} (hx : x ∈ T.sym c) :
    T.homologicalCode.chainWeight x = T.fullWeight c x := by
  rw [T.chainWeight_eq_resWeight_add_fullWeight c, resWeight, Finset.card_eq_zero.2, zero_add]
  exact Finset.filter_eq_empty_iff.2 fun q _ h => h.1 ((mem_sym_iff.1 hx q) ▸ h.2)

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
