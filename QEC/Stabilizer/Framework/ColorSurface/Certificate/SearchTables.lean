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

/-! ## The predicate on closed walks

A connected component of the walk's edges in the shrunk lattice is stored as
one number: bit `f + 1` says that the vertex `f` belongs to it, and bit `0` is
the parity of its number of edges. The search maintains the list of
components along the walk (`addComp`, an untrusted computation), and `okWalk`
checks, for the components of odd parity only, the three properties that the
bound uses: they are pairwise disjoint, no edge of the walk leaves one of
them, and each contains an odd number of edges. Keeping this to a few
big-number operations per edge matters: the kernel spends about 50 µs and
several kilobytes of cache on every step of a structural recursion. -/

/-- Add the edge with sides `a` and `b` to a list of components: the
components containing `a` or `b` are merged with the edge. -/
def addComp (comps : List ℕ) (a b : ℕ) : List ℕ :=
  (comps.filter fun c => Nat.testBit c (a + 1) || Nat.testBit c (b + 1)).foldl
    (fun x c => Nat.xor (Nat.lor x c) (Nat.land (Nat.land x c) 1))
    (Nat.lor (Nat.lor (Nat.shiftLeft 1 (a + 1)) (Nat.shiftLeft 1 (b + 1))) 1) ::
  comps.filter fun c => !(Nat.testBit c (a + 1) || Nat.testBit c (b + 1))

/-- The vertex sets of the listed components are pairwise disjoint. -/
def disjointB : List ℕ → Bool
  | [] => true
  | c :: cs =>
    (cs.all fun c' => Nat.beq (Nat.land (Nat.shiftRight c 1) (Nat.shiftRight c' 1)) 0) &&
      disjointB cs

theorem pairwise_of_disjointB : ∀ {l : List ℕ}, disjointB l = true →
    l.Pairwise fun c c' => (c >>> 1) &&& (c' >>> 1) = 0
  | [], _ => List.Pairwise.nil
  | c :: cs, h => by
    rw [disjointB, Bool.and_eq_true, List.all_eq_true] at h
    exact List.pairwise_cons.2 ⟨fun c' hc' => Nat.eq_of_beq_eq_true (h.1 c' hc'),
      pairwise_of_disjointB h.2⟩

/-- Two predicates that agree on the elements of a list are first satisfied
at the same position. -/
theorem findIdx_congr_of_mem {α : Type*} {p q : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, p x = q x) → l.findIdx p = l.findIdx q
  | [], _ => rfl
  | a :: l, h => by
    rw [List.findIdx_cons, List.findIdx_cons, h a List.mem_cons_self,
      findIdx_congr_of_mem fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The check on a closed walk with edges `acc`, whose two sides are given by
`fL` and `fR`, with the candidate components `comps`: at least `sys` edges,
and more than `lim` edges and odd components together. -/
def okWalk (lim sys : ℕ) (fL fR : ℕ → ℕ) (acc comps : List ℕ) : Bool :=
  Nat.ble sys acc.length &&
    Nat.blt lim (acc.length + (comps.filter fun c => Nat.testBit c 0).length) &&
    disjointB (comps.filter fun c => Nat.testBit c 0) &&
    (comps.filter fun c => Nat.testBit c 0).all fun c =>
      (acc.all fun e => Nat.testBit c (fL e + 1) == Nat.testBit c (fR e + 1)) &&
        Nat.beq ((acc.countP fun e => Nat.testBit c (fL e + 1)) % 2) 1

/-- `okWalk` establishes `WalkOK`. -/
theorem walkOK_of_okWalk {V E F : Type} (S : SurfaceGraph V E F) (encE : E → ℕ)
    (encF : F → ℕ) {lim sys : ℕ} {fL fR : ℕ → ℕ}
    (hL : ∀ e, fL (encE e) = encF (S.faceL e)) (hR : ∀ e, fR (encE e) = encF (S.faceR e))
    (W : List (E × V)) (comps : List ℕ)
    (h : okWalk lim sys fL fR ((W.map fun st => encE st.1).reverse) comps = true) :
    WalkOK S lim sys W := by
  set acc := (W.map fun st => encE st.1).reverse with hacc
  set odd := comps.filter fun c => Nat.testBit c 0 with hodd
  have hlen : acc.length = W.length := by simp [hacc]
  rw [okWalk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq,
    List.all_eq_true] at h
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := h
  have hpair := List.pairwise_iff_getElem.1 (pairwise_of_disjointB h3)
  have hmemacc : ∀ st ∈ W, encE st.1 ∈ acc := fun st hst => by
    rw [hacc, List.mem_reverse]
    exact List.mem_map.2 ⟨st, hst, rfl⟩
  -- a vertex lies in at most one of the odd components
  have hdisj : ∀ (f i j : ℕ) (hi : i < odd.length) (hj : j < odd.length), i < j →
      odd[i].testBit (f + 1) = true → odd[j].testBit (f + 1) = true → False := by
    intro f i j hi hj hij hbi hbj
    have h0 : ((odd[i] >>> 1) &&& (odd[j] >>> 1)).testBit f = false := by
      rw [hpair i j hi hj hij]
      exact Nat.zero_testBit f
    rw [Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftRight, Nat.add_comm 1 f,
      hbi, hbj] at h0
    exact absurd h0 (by decide)
  have hidx : ∀ (f r : ℕ) (hr : r < odd.length),
      odd.findIdx (fun c => c.testBit (f + 1)) = r ↔ odd[r].testBit (f + 1) = true := by
    intro f r hr
    rw [List.findIdx_eq hr]
    refine ⟨fun h => h.1, fun h => ⟨h, fun j hj => ?_⟩⟩
    by_contra hne
    exact hdisj f j r (hj.trans hr) hr hj (by simpa using hne) h
  refine ⟨hlen ▸ h1, fun f => odd.findIdx fun c => c.testBit (encF f + 1), List.range odd.length,
    List.nodup_range, by rw [List.length_range]; exact hlen ▸ h2, fun st hst => ?_,
    fun r hr => ?_⟩
  · -- the two sides of an edge of the walk lie in the same odd components
    refine findIdx_congr_of_mem fun c hc => ?_
    have hc' := Bool.and_eq_true_iff.1 (h4 c hc)
    have := List.all_eq_true.1 hc'.1 _ (hmemacc st hst)
    rw [beq_iff_eq, hL, hR] at this
    exact this
  · have hr' : r < odd.length := List.mem_range.1 hr
    have hc' := Bool.and_eq_true_iff.1 (h4 odd[r] (List.getElem_mem hr'))
    have hodd' : (acc.countP fun e => Nat.testBit odd[r] (fL e + 1)) % 2 = 1 :=
      Nat.eq_of_beq_eq_true hc'.2
    have hcount : (acc.countP fun e => Nat.testBit odd[r] (fL e + 1)) =
        (W.filter fun st =>
          (odd.findIdx fun c => c.testBit (encF (S.faceL st.1) + 1)) = r).length := by
      rw [hacc, List.countP_reverse, List.countP_map, List.countP_eq_length_filter]
      congr 1
      refine List.filter_congr fun st _ => Bool.eq_iff_iff.2 ?_
      simp only [Function.comp_apply, hL, decide_eq_true_eq]
      exact (hidx _ r hr').symm
    rw [← hcount]
    exact Nat.odd_iff.2 hodd'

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
    Y.aut g (D.nb 1 q) = D.nb 1 (Y.aut g q) ∧ Y.aut g (D.nb 2 q) = D.nb 2 (Y.aut g q) ∧
    Y.aut g q % Y.per = q % Y.per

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

/-- The Boolean check of the conditions of `Valid` on a range of triangles. -/
def checkIn (lo hi : ℕ) : Bool :=
  allIn lo hi fun q => decide (Y.OKAt D 0 q ∧ Y.OKAt D 1 q ∧ Y.OKAt D 2 q ∧
    (q < Y.per ∨ Y.arank (Y.aut 0 q) < Y.arank q ∨ Y.arank (Y.aut 1 q) < Y.arank q ∨
      Y.arank (Y.aut 2 q) < Y.arank q))

theorem ok_of_checkIn {lo hi : ℕ} (h : Y.checkIn D lo hi = true) :
    ∀ q, lo ≤ q → q < hi → Y.OKAt D 0 q ∧ Y.OKAt D 1 q ∧ Y.OKAt D 2 q ∧
      (q < Y.per ∨ Y.arank (Y.aut 0 q) < Y.arank q ∨ Y.arank (Y.aut 1 q) < Y.arank q ∨
        Y.arank (Y.aut 2 q) < Y.arank q) := forall_of_allIn h

variable {D Y}

/-- Every triangle can be moved into the base by an automorphism that
preserves the type `q % per` of every triangle. -/
theorem exists_isAut_lt_per (hD : D.Valid) (hY : Y.Valid D) (q : Fin D.n) :
    ∃ φ, (Tables.toTriangulation hD).IsAut φ ∧ (φ q).val < Y.per ∧
      ∀ q' : Fin D.n, (φ q').val % Y.per = q'.val % Y.per := by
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
    obtain ⟨-, -, h0, h1, h2, -⟩ := hg g q
    fin_cases c
    · exact h0
    · exact h1
    · exact h2
  refine ColorTriangulation.exists_isAut_base (T := Tables.toTriangulation hD) [φ 0, φ 1, φ 2] ?_
    (fun q : Fin D.n => q.val < Y.per) (fun q : Fin D.n => Y.arank q)
    (fun q : Fin D.n => q.val % Y.per) ?_ (fun (q : Fin D.n) => ?_) q
  · intro ψ hψ
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact haut 0
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact haut 1
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact haut 2
    · exact absurd hψ List.not_mem_nil
  · intro ψ hψ q'
    have key : ∀ g : Fin 3, (φ g q').val % Y.per = q'.val % Y.per :=
      fun g => (hg g q').2.2.2.2.2
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact key 0
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact key 1
    rcases List.mem_cons.1 hψ with rfl | hψ
    · exact key 2
    · exact absurd hψ List.not_mem_nil
  · obtain ⟨-, -, -, hb | h0 | h1 | h2⟩ := hY q q.2
    · exact Or.inl hb
    · exact Or.inr ⟨φ 0, List.mem_cons_self, h0⟩
    · exact Or.inr ⟨φ 1, List.mem_cons_of_mem _ List.mem_cons_self, h1⟩
    · exact Or.inr ⟨φ 2, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), h2⟩

end SymTables

end Quantum.Stabilizer.ColorSurface
