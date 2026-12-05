module

public import QEC.Stabilizer.Framework.ColorSurface.Certificate.RestrictedGraph
public import QEC.Stabilizer.Framework.ColorSurface.Subdivision

/-!
# Signatures that detect the homology of a restricted lattice

The cycle search of `lt_chainWeight_of_search` needs signatures on the edges
of the restricted lattice of a color `c` that are nonzero on every restricted
cycle which is not a boundary. `ColorTriangulation.Detects` states this for
signatures given on the triangles, without naming the edges, which is the form
that passes to a subdivision (`Subdivision.detects`). Here are its two ends:

* `detects_of_treeCotree`: a tree–cotree certificate on a naming of the edges
  gives `Detects`;
* `exists_sigBit_ne_zero_of_detects`: `Detects`, for signatures that agree on
  the two triangles of an edge, gives the hypothesis of the search for any
  naming of the edges.
-/

@[expose] public section

namespace Quantum.Stabilizer.ColorSurface

open scoped BigOperators

namespace EdgeSection

variable {T : ColorTriangulation} {c : Fin 3} {E : Type} [Fintype E] (σ : EdgeSection T c E)

/-- A signature functional on the restriction of a chain, as a sum over the
triangles. -/
theorem sigBit_chain (sig : E → ℕ) (i : ℕ) (x : T.Q → ZMod 2) :
    sigBit sig i (σ.chain x) =
      ∑ q, x q * (if (sig (σ.num q)).testBit i then 1 else 0 : ZMod 2) := by
  rw [sigBit_apply]
  refine Eq.trans ?_
    (σ.sum_eq fun q => x q * (if (sig (σ.num q)).testBit i then 1 else 0 : ZMod 2)).symm
  refine Finset.sum_congr rfl fun e _ => ?_
  simp only [σ.num_nb, σ.num_dart, chain_apply, add_mul]

end EdgeSection

namespace ColorTriangulation

variable {T : ColorTriangulation} {c : Fin 3} {E : Type} [Fintype E]

/-- **A tree–cotree certificate shows that signatures detect the homology.** -/
theorem detects_of_treeCotree {a b : Fin 3} (hac : a ≠ c) (hbc : b ≠ c) (hab : a ≠ b)
    (σ : EdgeSection T c E) (sig : E → ℕ) (C : TreeCotree (T.restricted a b σ) sig)
    (hsigF : ∀ i t, sigBit sig i ((T.restricted a b σ).faceBd t) = 0) :
    T.Detects c fun q => sig (σ.num q) := by
  classical
  intro y hy hsig
  have hbd := (bd_chain_eq_zero_iff σ hac hbc hab y).2 hy
  obtain ⟨t, ht⟩ := C.exists_faceBd_eq (bd_faceBd σ hac hbc) hsigF hbd
    (fun i => (σ.sigBit_chain sig i y).trans (hsig i))
  exact (mem_resBoundaries_iff (a := a) (b := b) σ y).2 ⟨t, ht⟩

/-- Signatures on the triangles that detect the homology and agree on the two
triangles of every edge give signatures on the edges, for any naming of the
edges, that are nonzero on every restricted cycle which is not a boundary. -/
theorem exists_sigBit_ne_zero_of_detects (σ : EdgeSection T c E) {ω : T.Q → ℕ}
    (h : T.Detects c ω) (hω : ∀ q, ω (T.nb c q) = ω q) {y : T.Q → ZMod 2}
    (hy : y ∈ T.resCycles c) (hynb : y ∉ T.resBoundaries c) :
    ∃ i, sigBit (fun e => ω (σ.dart e)) i (σ.chain y) ≠ 0 := by
  by_contra hno
  push Not at hno
  refine hynb (h y hy fun i => ?_)
  have hq : ∀ q, ω (σ.dart (σ.num q)) = ω q := fun q => by
    rcases σ.dart_num q with h' | h'
    · rw [h']
    · rw [h', hω]
  have h1 := hno i
  rw [σ.sigBit_chain] at h1
  simpa only [hq] using h1

end ColorTriangulation

end Quantum.Stabilizer.ColorSurface
