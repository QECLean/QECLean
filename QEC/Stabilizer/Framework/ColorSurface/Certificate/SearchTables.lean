module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.Tables

/-!
# Table certificates for the lower bound of one color

`ColorTables` holds, for one color `c` of a table triangulation, everything
`lt_chainWeight_of_search` needs, as functions on natural numbers:

* a numbering of the `c`-edges (`num`, `dart`), sorted so that parallel edges
  would be adjacent;
* signatures `sig` with a tree–cotree certificate (`par`, `pos`, `up`,
  `depth`, `kind`, `wit`, `loEdge`);
* adjacency lists for the restricted lattice;
* for every base dart, the potentials `d0`, `d1`, `pre` of the cycle search.

`SymTables` holds three automorphisms and a rank that certifies that every
triangle can be moved into the base set `{q | q < per}`.

`ColorTables.Valid` is the conjunction of the local conditions, each of the
form `∀ i < N, P i` with `P` decidable, plus the outcome of the searches;
`ColorTables.check` is its Boolean form for the kernel. The theorem
`ColorTables.lt_chainWeight` turns valid tables into the lower bound.

The predicate checked on each closed walk found is `okWalk`: it labels the
vertices of color `c` by the connected components of the walk's edges in the
shrunk lattice (an untrusted computation), and checks that the labelling is
constant along the edges and that enough components contain an odd number of
edges.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators
open Homological

/-! ## The predicate on closed walks -/

/-- The label of a vertex in an association list; a vertex not listed is its
own label. -/
def labelOf (labs : List (ℕ × ℕ)) (f : ℕ) : ℕ :=
  match labs.find? fun p => Nat.beq p.1 f with
  | some p => p.2
  | none => f

/-- Merge the classes of the two ends of an edge. -/
def mergeLab (labs : List (ℕ × ℕ)) (st : ℕ × ℕ) : List (ℕ × ℕ) :=
  (st.1, labelOf labs st.1) :: (st.2, labelOf labs st.1) ::
    if Nat.beq (labelOf labs st.1) (labelOf labs st.2) then labs
    else labs.map fun p =>
      if Nat.beq p.2 (labelOf labs st.2) then (p.1, labelOf labs st.1) else p

/-- The check on a closed walk with edges `acc`, whose two sides are given by
`fL` and `fR`: at least `sys` edges, and more than `lim` edges and odd
components together. -/
def okWalk (lim sys : ℕ) (fL fR : ℕ → ℕ) (acc : List ℕ) : Bool :=
  let labs := acc.foldl (fun l e => mergeLab l (fL e, fR e)) []
  let els := acc.map fun e => labelOf labs (fL e)
  let ers := acc.map fun e => labelOf labs (fR e)
  let R := els.eraseDups.filter fun r => Nat.beq (els.count r % 2) 1
  Nat.ble sys acc.length && (els == ers) && decide R.Nodup &&
    Nat.blt lim (acc.length + R.length)

/-- `okWalk` establishes `WalkOK`. -/
theorem walkOK_of_okWalk {V E F : Type} (S : SurfaceGraph V E F) (encE : E → ℕ)
    (encF : F → ℕ) {lim sys : ℕ} {fL fR : ℕ → ℕ}
    (hL : ∀ e, fL (encE e) = encF (S.faceL e)) (hR : ∀ e, fR (encE e) = encF (S.faceR e))
    (W : List (E × V))
    (h : okWalk lim sys fL fR ((W.map fun st => encE st.1).reverse) = true) :
    WalkOK S lim sys W := by
  set acc := (W.map fun st => encE st.1).reverse with hacc
  set labs := acc.foldl (fun l e => mergeLab l (fL e, fR e)) [] with hlabs
  set els := acc.map fun e => labelOf labs (fL e) with hels
  set R := els.eraseDups.filter fun r => Nat.beq (els.count r % 2) 1 with hRdef
  have hlen : acc.length = W.length := by simp [hacc]
  have h' : (Nat.ble sys acc.length && (els == acc.map fun e => labelOf labs (fR e)) &&
      decide R.Nodup && Nat.blt lim (acc.length + R.length)) = true := h
  simp only [Bool.and_eq_true, Nat.ble_eq, beq_iff_eq, decide_eq_true_eq, Nat.blt_eq] at h'
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h'
  refine ⟨hlen ▸ h1, fun f => labelOf labs (encF f), R, h3, hlen ▸ h4, fun st hst => ?_,
    fun r hr => ?_⟩
  · have hmem : encE st.1 ∈ acc := by
      rw [hacc, List.mem_reverse]
      exact List.mem_map.2 ⟨st, hst, rfl⟩
    have := List.map_inj_left.1 h2 _ hmem
    rwa [hL, hR] at this
  · have hodd : els.count r % 2 = 1 := by
      have := (List.mem_filter.1 hr).2
      exact Nat.eq_of_beq_eq_true this
    have hcount : els.count r =
        (W.filter fun st => labelOf labs (encF (S.faceL st.1)) = r).length := by
      rw [hels, hacc, List.map_reverse, List.count_reverse, List.map_map, List.count,
        List.countP_map, List.countP_eq_length_filter]
      congr 1
      refine List.filter_congr fun st _ => Bool.eq_iff_iff.2 ?_
      simp [hL]
    rw [← hcount]
    exact Nat.odd_iff.2 hodd

/-! ## Symmetry tables -/

/-- Three automorphisms of a table triangulation, each an involution, with a
rank certifying that every triangle can be moved below `per`. -/
structure SymTables where
  /-- `aut g q`: the image of the triangle `q` under the generator `g`. -/
  aut : ℕ → ℕ → ℕ
  /-- The base triangles are those below `per`. -/
  per : ℕ
  /-- A rank that some generator decreases outside the base. -/
  arank : ℕ → ℕ

namespace SymTables

variable (D : Tables) (Y : SymTables)

/-- The local conditions on the generator `g` at the triangle `q`. -/
def OKAt (g q : ℕ) : Prop :=
  Y.aut g q < D.n ∧ Y.aut g (Y.aut g q) = q ∧ Y.aut g (D.nb 0 q) = D.nb 0 (Y.aut g q) ∧
    Y.aut g (D.nb 1 q) = D.nb 1 (Y.aut g q) ∧ Y.aut g (D.nb 2 q) = D.nb 2 (Y.aut g q)

instance (g q : ℕ) : Decidable (Y.OKAt D g q) := by
  unfold OKAt
  infer_instance

/-- The symmetry tables are valid for the triangulation tables `D`. -/
def Valid : Prop := ∀ q < D.n, Y.OKAt D 0 q ∧ Y.OKAt D 1 q ∧ Y.OKAt D 2 q ∧
  (q < Y.per ∨ Y.arank (Y.aut 0 q) < Y.arank q ∨ Y.arank (Y.aut 1 q) < Y.arank q ∨
    Y.arank (Y.aut 2 q) < Y.arank q)

/-- The Boolean check of `Valid`. -/
def check : Bool := allBelow D.n fun q => decide (Y.OKAt D 0 q ∧ Y.OKAt D 1 q ∧ Y.OKAt D 2 q ∧
  (q < Y.per ∨ Y.arank (Y.aut 0 q) < Y.arank q ∨ Y.arank (Y.aut 1 q) < Y.arank q ∨
    Y.arank (Y.aut 2 q) < Y.arank q))

theorem valid_of_check (h : Y.check D = true) : Y.Valid D := forall_lt_of_allBelow h

variable {D Y}

/-- Every triangle can be moved into the base by an automorphism. -/
theorem exists_isAut_lt_per (hD : D.Valid) (hY : Y.Valid D) (q : Fin D.n) :
    ∃ φ, (Tables.toTriangulation hD).IsAut φ ∧ (φ q).val < Y.per := by
  have hg : ∀ g : Fin 3, ∀ q : Fin D.n, Y.OKAt D g q := fun g q => by
    obtain ⟨h0, h1, h2, -⟩ := hY q q.2
    fin_cases g
    · exact h0
    · exact h1
    · exact h2
  let f : Fin 3 → Fin D.n → Fin D.n := fun g q => ⟨Y.aut g q, (hg g q).1⟩
  have hinv : ∀ g, Function.Involutive (f g) := fun g q => Fin.ext (hg g q).2.1
  let φ : Fin 3 → Equiv.Perm (Tables.toTriangulation hD).Q := fun g => (hinv g).toPerm
  have haut : ∀ g, (Tables.toTriangulation hD).IsAut (φ g) := fun g c (q : Fin D.n) => by
    apply Fin.ext
    change Y.aut g (D.nb c q.val) = D.nb c (Y.aut g q.val)
    obtain ⟨-, -, h0, h1, h2⟩ := hg g q
    fin_cases c
    · exact h0
    · exact h1
    · exact h2
  refine ColorTriangulation.exists_isAut_base (T := Tables.toTriangulation hD) [φ 0, φ 1, φ 2] ?_
    (fun q : Fin D.n => q.val < Y.per) (fun q : Fin D.n => Y.arank q)
    (fun (q : Fin D.n) => ?_) q
  · intro ψ hψ
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact haut 0
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact haut 1
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact haut 2
    · exact absurd hψ List.not_mem_nil
  · obtain ⟨-, -, -, hb | h0 | h1 | h2⟩ := hY q q.2
    · exact Or.inl hb
    · exact Or.inr ⟨φ 0, List.mem_cons_self, h0⟩
    · exact Or.inr ⟨φ 1, List.mem_cons_of_mem _ List.mem_cons_self, h1⟩
    · exact Or.inr ⟨φ 2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h2⟩

end SymTables

end Quantum.Stabilizer.ColorSurface
