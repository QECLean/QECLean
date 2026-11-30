module

public import QEC.Stabilizer.Framework.ColorSurface.Triangulation
public import QEC.Stabilizer.Framework.Homological.Distance

/-!
# Restriction of a color code to one color: qubits as darts

Fix a color `c`. The sides opposite the vertices of color `c` (the *`c`-edges*)
are the pairs `{q, nb c q}`. They are the edges of two graphs:

* the **shrunk lattice** `S_c`, on the vertices of color `c`: the edge
  `{q, nb c q}` joins `vtx c q` and `vtx c (nb c q)`;
* the **restricted lattice** `R_c`, on the vertices of the other two colors:
  the same edge joins the two vertices that `q` and `nb c q` share. `R_c` is
  the dual cellulation of `S_c`; its faces are the vertices of color `c`.

A triangle `q` is the *dart* (half-edge) of `S_c` at `vtx c q` on the edge
`{q, nb c q}`. For a chain `x` of triangles, the edges carrying exactly one
dart of `x` form its restriction `γ_c(x)`, a chain of `R_c`, and those
carrying two form `F_c(x)`.

No type of edges is introduced: a chain of `R_c` is represented by any `x`
restricting to it, i.e. by a chain of triangles modulo `sym c`, the chains
containing both darts or neither of every `c`-edge.

## Main definitions

* `pull c`, `push c`: a function on vertices pulled back along `vtx c`, and a
  chain of triangles summed over the stars of the vertices of color `c`;
* `res c`: `res c x q = x q + x (nb c q)`, the restriction as a function on
  darts; `sym c` is its kernel;
* `chk c`: the combinations of the checks of color `c`;
* `resCycles c`, `resBoundaries c`: the chains of triangles whose restriction
  is a cycle, resp. a boundary, of `R_c`;
* `resWeight c x`, `fullWeight c x`: the number of edges of `γ_c(x)`, and twice
  the number of edges of `F_c(x)`.

## Main statements

* `mem_cycles_iff`: `x` has zero syndrome iff `γ_c(x)` is a cycle of `R_c` and
  every vertex of color `c` carries an even number of darts of `x`;
* `chainWeight_eq_resWeight_add_fullWeight`, `even_fullWeight`: the weight
  identity `|x| = |γ_c(x)| + 2 |F_c(x)|`;
* `boundaries_le_resBoundaries`: restriction maps stabilizers to boundaries.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

namespace ColorTriangulation

variable (T : ColorTriangulation)

/-! ## Pulling back and pushing forward along `vtx c` -/

/-- A function on vertices, read at the vertex of color `c` of each triangle.
Its values on vertices of other colors do not matter. -/
def pull (c : Fin 3) : (T.V → ZMod 2) →ₗ[ZMod 2] (T.Q → ZMod 2) where
  toFun v q := v (T.vtx c q)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem pull_apply (c : Fin 3) (v : T.V → ZMod 2) (q : T.Q) :
    T.pull c v q = v (T.vtx c q) := rfl

/-- A chain of triangles summed over the star of each vertex of color `c`:
the syndrome of `x` at the vertices of color `c`. -/
def push (c : Fin 3) : (T.Q → ZMod 2) →ₗ[ZMod 2] (T.V → ZMod 2) where
  toFun x f := ∑ q, if T.vtx c q = f then x q else 0
  map_add' x y := by
    ext f
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp
  map_smul' r x := by
    ext f
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun q _ => by split_ifs <;> simp

@[simp] theorem push_apply (c : Fin 3) (x : T.Q → ZMod 2) (f : T.V) :
    T.push c x f = ∑ q, if T.vtx c q = f then x q else 0 := rfl

/-- The syndrome of `x` at a vertex is `push` for the color of that vertex. -/
theorem syndrome_apply (x : T.Q → ZMod 2) (f : T.V) :
    SelfDual.syndrome T.check x f = T.push (T.col f) x f := by
  simp [check, ite_mul]

/-- `push c` vanishes at the vertices of other colors. -/
theorem push_apply_of_col_ne {c : Fin 3} {f : T.V} (h : T.col f ≠ c) (x : T.Q → ZMod 2) :
    T.push c x f = 0 :=
  Finset.sum_eq_zero fun q _ => ite_eq_right_iff.2 fun hq =>
    absurd (by rw [← hq]; exact T.col_vtx c q) h

/-- A chain has zero syndrome iff `push c` kills it for every color `c`. -/
theorem syndrome_eq_zero_iff (x : T.Q → ZMod 2) :
    SelfDual.syndrome T.check x = 0 ↔ ∀ c, T.push c x = 0 := by
  refine ⟨fun h c => funext fun f => ?_, fun h => funext fun f => ?_⟩
  · by_cases hf : T.col f = c
    · rw [← hf, ← T.syndrome_apply, h]
    · exact T.push_apply_of_col_ne hf x
  · rw [T.syndrome_apply, h]

/-- A combination of checks is the sum of its pullbacks along the three
colors. -/
theorem checkCombination_eq_sum_pull (v : T.V → ZMod 2) :
    SelfDual.checkCombination T.check v = ∑ c, T.pull c v := by
  funext q
  rw [SelfDual.checkCombination_apply, Finset.sum_apply]
  simp only [pull_apply]
  have h : ∀ f, v f * T.check f q = ∑ c, if T.vtx c q = f then v f else 0 := fun f => by
    rw [Finset.sum_eq_single (T.col f)
      (fun c _ hc => ite_eq_right_iff.2 fun hq =>
        absurd (by rw [← hq]; exact T.col_vtx c q) hc.symm)
      (fun h => absurd (Finset.mem_univ _) h)]
    unfold check
    split_ifs <;> simp
  simp_rw [h]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun c _ => by simp

/-- The pullback along the color `c` is the combination of the checks of color
`c` with the same coefficients. -/
theorem pull_eq_checkCombination (c : Fin 3) (v : T.V → ZMod 2) :
    T.pull c v = SelfDual.checkCombination T.check (fun f => if T.col f = c then v f else 0) := by
  rw [checkCombination_eq_sum_pull]
  funext q
  rw [Finset.sum_apply, Finset.sum_eq_single c
    (fun a _ ha => by simp [T.col_vtx, ha]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [T.col_vtx]

/-! ## The subspaces attached to a color -/

/-- The restriction of a chain of triangles to the color `c`, as a function on
darts: `1` on the darts of the edges that carry exactly one dart of `x`. -/
def res (c : Fin 3) : (T.Q → ZMod 2) →ₗ[ZMod 2] (T.Q → ZMod 2) where
  toFun x q := x q + x (T.nb c q)
  map_add' x y := by
    ext q
    simp only [Pi.add_apply]
    ring
  map_smul' r x := by
    ext q
    simp [mul_add]

@[simp] theorem res_apply (c : Fin 3) (x : T.Q → ZMod 2) (q : T.Q) :
    T.res c x q = x q + x (T.nb c q) := rfl

/-- The chains that contain both darts or neither of every `c`-edge: the
kernel of the restriction to `c`. -/
def sym (c : Fin 3) : Submodule (ZMod 2) (T.Q → ZMod 2) := LinearMap.ker (T.res c)

/-- The combinations of the checks of color `c`: the chains that are constant
on the star of every vertex of color `c`. -/
def chk (c : Fin 3) : Submodule (ZMod 2) (T.Q → ZMod 2) := LinearMap.range (T.pull c)

/-- The chains whose restriction to `c` is a boundary of the restricted
lattice `R_c`, i.e. a sum of faces of `R_c`. A face of `R_c` is a vertex of
color `c`, and its boundary is the restriction of its check. -/
def resBoundaries (c : Fin 3) : Submodule (ZMod 2) (T.Q → ZMod 2) := T.chk c ⊔ T.sym c

/-- The chains whose restriction to `c` is a cycle of the restricted lattice
`R_c`: the syndrome vanishes at the vertices of the other two colors. -/
def resCycles (c : Fin 3) : Submodule (ZMod 2) (T.Q → ZMod 2) where
  carrier := {x | ∀ a, a ≠ c → T.push a x = 0}
  add_mem' hx hy a ha := by rw [map_add, hx a ha, hy a ha, add_zero]
  zero_mem' a _ := map_zero _
  smul_mem' r x hx a ha := by rw [map_smul, hx a ha, smul_zero]

variable {T}

theorem mem_sym_iff {c : Fin 3} {x : T.Q → ZMod 2} :
    x ∈ T.sym c ↔ ∀ q, x (T.nb c q) = x q := by
  refine ⟨fun h q => ?_, fun h => funext fun q => ?_⟩
  · have := congrFun (LinearMap.mem_ker.1 h) q
    rw [res_apply, Pi.zero_apply, ← CharTwo.sub_eq_add, sub_eq_zero] at this
    exact this.symm
  · rw [res_apply, h, Pi.zero_apply, CharTwo.add_self_eq_zero]

theorem mem_resCycles_iff {c : Fin 3} {x : T.Q → ZMod 2} :
    x ∈ T.resCycles c ↔ ∀ a, a ≠ c → T.push a x = 0 := Iff.rfl

/-- A chain is a combination of the checks of color `c` iff it is constant on
the star of every vertex of color `c`. -/
theorem mem_chk_iff {c : Fin 3} {x : T.Q → ZMod 2} :
    x ∈ T.chk c ↔ ∀ q q', T.vtx c q = T.vtx c q' → x q = x q' := by
  classical
  refine ⟨?_, fun h => ?_⟩
  · rintro ⟨v, rfl⟩ q q' hq
    simp only [pull_apply, hq]
  · refine ⟨fun f => if hf : ∃ q, T.vtx c q = f then x hf.choose else 0, funext fun q => ?_⟩
    have hf : ∃ q', T.vtx c q' = T.vtx c q := ⟨q, rfl⟩
    rw [pull_apply]
    split_ifs
    exact h _ _ hf.choose_spec

variable (T)

/-- The checks of a color `a` contain both darts or neither of every edge of
another color `c`. -/
theorem chk_le_sym {a c : Fin 3} (h : a ≠ c) : T.chk a ≤ T.sym c := by
  rintro _ ⟨v, rfl⟩
  exact mem_sym_iff.2 fun q => by simp only [pull_apply, T.vtx_nb a c h]

/-- A chain that contains both darts or neither of every `c`-edge has zero
syndrome at the vertices of the other colors: the restricted cycle condition
only depends on the restriction. -/
theorem sym_le_ker_push {a c : Fin 3} (h : a ≠ c) : T.sym c ≤ LinearMap.ker (T.push a) := by
  intro x hx
  refine LinearMap.mem_ker.2 (funext fun f => ?_)
  exact T.sum_eq_zero_of_nb_invariant c _ fun q => by
    rw [T.vtx_nb a c h, mem_sym_iff.1 hx]

/-- The checks of color `c` have zero syndrome at the vertices of every
color. -/
theorem chk_le_ker_push (a c : Fin 3) : T.chk c ≤ LinearMap.ker (T.push a) := by
  obtain ⟨b, hba, hbc⟩ := exists_ne_ne a c
  exact (T.chk_le_sym hbc.symm).trans (T.sym_le_ker_push hba.symm)

/-- Boundaries of the restricted lattice are cycles. -/
theorem resBoundaries_le_resCycles (c : Fin 3) : T.resBoundaries c ≤ T.resCycles c :=
  sup_le (fun _ hx a _ => LinearMap.mem_ker.1 (T.chk_le_ker_push a c hx))
    (fun _ hx _ ha => LinearMap.mem_ker.1 (T.sym_le_ker_push ha hx))

/-- The combinations of checks are spanned by the three colors. -/
theorem boundaries_eq_iSup_chk : T.homologicalCode.boundaries = ⨆ c, T.chk c := by
  rw [boundaries_eq]
  refine le_antisymm ?_ (iSup_le fun c => ?_)
  · rintro _ ⟨v, rfl⟩
    rw [checkCombination_eq_sum_pull]
    exact Submodule.sum_mem _ fun c _ => Submodule.mem_iSup_of_mem c ⟨v, rfl⟩
  · rintro _ ⟨v, rfl⟩
    exact ⟨_, (T.pull_eq_checkCombination c v).symm⟩

/-- The checks of color `c` are stabilizers. -/
theorem chk_le_boundaries (c : Fin 3) : T.chk c ≤ T.homologicalCode.boundaries :=
  T.boundaries_eq_iSup_chk ▸ le_iSup T.chk c

/-- Restriction to any color maps stabilizers to boundaries of the restricted
lattice. -/
theorem boundaries_le_resBoundaries (c : Fin 3) :
    T.homologicalCode.boundaries ≤ T.resBoundaries c := by
  rw [boundaries_eq_iSup_chk]
  refine iSup_le fun a => ?_
  by_cases h : a = c
  · exact h ▸ le_sup_left
  · exact (T.chk_le_sym h).trans le_sup_right

variable {T}

theorem mem_cycles_iff_forall_push {x : T.Q → ZMod 2} :
    x ∈ T.homologicalCode.cycles ↔ ∀ c, T.push c x = 0 := by
  rw [cycles_eq, LinearMap.mem_ker, syndrome_eq_zero_iff]

/-- **Codewords in the dart picture.** A chain `x` commutes with every check
iff its restriction to `c` is a cycle of the restricted lattice `R_c` and
every vertex of color `c` carries an even number of darts of `x`. -/
theorem mem_cycles_iff (c : Fin 3) {x : T.Q → ZMod 2} :
    x ∈ T.homologicalCode.cycles ↔ x ∈ T.resCycles c ∧ T.push c x = 0 := by
  rw [mem_cycles_iff_forall_push]
  refine ⟨fun h => ⟨fun a _ => h a, h c⟩, fun h a => ?_⟩
  by_cases ha : a = c
  · exact ha ▸ h.2
  · exact h.1 a ha

variable (T)

/-- Zero-syndrome chains restrict to cycles of the restricted lattice. -/
theorem cycles_le_resCycles (c : Fin 3) : T.homologicalCode.cycles ≤ T.resCycles c :=
  fun _ hx => ((mem_cycles_iff c).1 hx).1

/-! ## The weight identity -/

/-- The number of edges of the restriction `γ_c(x)`: the edges carrying
exactly one dart of `x`, counted by that dart. -/
def resWeight (c : Fin 3) (x : T.Q → ZMod 2) : ℕ :=
  (Finset.univ.filter fun q => x q ≠ 0 ∧ x (T.nb c q) = 0).card

/-- Twice the number of edges of `F_c(x)`: the darts of `x` whose edge carries
both of its darts. -/
def fullWeight (c : Fin 3) (x : T.Q → ZMod 2) : ℕ :=
  (Finset.univ.filter fun q => x q ≠ 0 ∧ x (T.nb c q) ≠ 0).card

/-- **The weight identity** `|x| = |γ_c(x)| + 2 |F_c(x)|`: every dart of `x`
lies on an edge with one dart of `x` or on an edge with two. -/
theorem chainWeight_eq_resWeight_add_fullWeight (c : Fin 3) (x : T.Q → ZMod 2) :
    T.homologicalCode.chainWeight x = T.resWeight c x + T.fullWeight c x := by
  unfold HomologicalCode.chainWeight HomologicalCode.chainSupport resWeight fullWeight
  rw [← Finset.filter_filter, ← Finset.filter_filter]
  exact (Finset.card_filter_add_card_filter_not _).symm

/-- The darts of `x` on edges carrying two of them come in pairs. -/
theorem even_fullWeight (c : Fin 3) (x : T.Q → ZMod 2) : Even (T.fullWeight c x) := by
  rw [← ZMod.natCast_eq_zero_iff_even, fullWeight, Finset.card_eq_sum_ones, Nat.cast_sum]
  exact Finset.sum_involution (fun q _ => T.nb c q)
    (fun q _ => by simpa using CharTwo.add_self_eq_zero (1 : ZMod 2))
    (fun q _ _ => T.nb_ne c q)
    (fun q hq => by
      rw [Finset.mem_filter] at hq ⊢
      exact ⟨Finset.mem_univ _, hq.2.2, by rw [T.nb_nb]; exact hq.2.1⟩)
    (fun q _ => T.nb_nb c q)

/-- The check of a vertex, as a sum over the three colors: only the color of
the vertex contributes. -/
theorem check_eq_sum (f : T.V) (q : T.Q) :
    T.check f q = ∑ c, if T.vtx c q = f then 1 else 0 := by
  rw [Finset.sum_eq_single (T.col f)
    (fun c _ hc => ite_eq_right_iff.2 fun hq =>
      absurd (by rw [← hq]; exact T.col_vtx c q) hc.symm)
    (fun h => absurd (Finset.mem_univ _) h)]
  rfl

/-- **Parity.** Every zero-syndrome chain has even weight: the stars of the
vertices of one color partition the triangles. -/
theorem even_chainWeight_of_mem_cycles {x : T.Q → ZMod 2}
    (hx : x ∈ T.homologicalCode.cycles) : Even (T.homologicalCode.chainWeight x) := by
  have h01 : ∀ u : ZMod 2, (if u ≠ 0 then (1 : ZMod 2) else 0) = u := by decide
  rw [← ZMod.natCast_eq_zero_iff_even, HomologicalCode.chainWeight,
    HomologicalCode.chainSupport, Finset.card_filter, Nat.cast_sum]
  simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, h01]
  have hp : ∑ f, T.push 0 x f = 0 := by
    rw [mem_cycles_iff_forall_push.1 hx 0]
    simp
  simp only [push_apply] at hp
  rw [Finset.sum_comm] at hp
  rw [← hp]
  exact Finset.sum_congr rfl fun q _ => by simp

/-- The restriction has at most the weight of the chain. -/
theorem resWeight_le_chainWeight (c : Fin 3) (x : T.Q → ZMod 2) :
    T.resWeight c x ≤ T.homologicalCode.chainWeight x :=
  (T.chainWeight_eq_resWeight_add_fullWeight c x).symm ▸ Nat.le_add_right _ _

/-- The number of darts on which `res c x` is nonzero is twice the number of
edges of the restriction: `resWeight` only depends on the restriction. -/
theorem card_support_res (c : Fin 3) (x : T.Q → ZMod 2) :
    (Finset.univ.filter fun q => T.res c x q ≠ 0).card = 2 * T.resWeight c x := by
  have hsplit : (Finset.univ.filter fun q => T.res c x q ≠ 0) =
      (Finset.univ.filter fun q => x q ≠ 0 ∧ x (T.nb c q) = 0) ∪
        (Finset.univ.filter fun q => x q = 0 ∧ x (T.nb c q) ≠ 0) := by
    ext q
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    rw [res_apply]
    generalize x q = u
    generalize x (T.nb c q) = w
    revert u w
    decide
  have hdisj : Disjoint (Finset.univ.filter fun q => x q ≠ 0 ∧ x (T.nb c q) = 0)
      (Finset.univ.filter fun q => x q = 0 ∧ x (T.nb c q) ≠ 0) :=
    Finset.disjoint_filter.2 fun q _ h h' => h.1 h'.1
  have hcard : (Finset.univ.filter fun q => x q = 0 ∧ x (T.nb c q) ≠ 0).card =
      T.resWeight c x :=
    Finset.card_bij' (fun q _ => T.nb c q) (fun q _ => T.nb c q)
      (fun q hq => by
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_univ _, hq.2.2, by rw [T.nb_nb]; exact hq.2.1⟩)
      (fun q hq => by
        rw [Finset.mem_filter] at hq ⊢
        exact ⟨Finset.mem_univ _, hq.2.2, by rw [T.nb_nb]; exact hq.2.1⟩)
      (fun q _ => T.nb_nb c q) (fun q _ => T.nb_nb c q)
  rw [hsplit, Finset.card_union_of_disjoint hdisj, hcard, resWeight, two_mul]

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
