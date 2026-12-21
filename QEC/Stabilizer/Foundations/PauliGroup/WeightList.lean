module

public import QEC.Stabilizer.Foundations.PauliGroup.NQubitElement

/-!
# List-based Pauli weight for kernel checks

`NQubitPauliGroupElement.weight` is the cardinality of a `Finset` filter.
Checking a bound such as `∀ g ∈ L, weight g ≤ w` on a literal list by
`decide +kernel` makes the kernel reduce that `Finset` computation together with
the list quantification, which can exceed the kernel's recursion limit
(`deep recursion detected`) already for lists of short words, e.g. `n = 5`.

`weightList` computes the same number as a `List.sum` over `List.finRange n`,
which the kernel reduces with a shallow recursion. `weight_eq_weightList` is the
bridge: a kernel check stated with `weightList` transfers to `weight`.
`weight_le_of_weightList` packages the common case, a Boolean check that every
element of a generator list has list-weight at most `w`.

The pattern is the one used for kernel-checked certificates elsewhere in the
library: replace the definition that reduces badly in the kernel by a
structurally simple one, and prove once that the two agree.
-/

@[expose] public section

namespace Quantum

namespace NQubitPauliGroupElement

/-- The Pauli weight computed as a list sum over the qubits, for kernel
evaluation. Equal to `weight` by `weight_eq_weightList`. -/
def weightList {n : ℕ} (g : NQubitPauliGroupElement n) : ℕ :=
  ((List.finRange n).map fun q => if g.operators q = PauliOperator.I then 0 else 1).sum

/-- The list-based weight agrees with the Pauli weight. -/
theorem weight_eq_weightList {n : ℕ} (g : NQubitPauliGroupElement n) :
    weight g = weightList g := by
  simp only [weight, NQubitPauliOperator.weight, NQubitPauliOperator.support, Finset.card_filter,
    weightList, Fin.sum_univ_def, ite_not]

/-- A Boolean check that every element of `L` has list-weight at most `w` gives
the corresponding bound on the Pauli weight. -/
theorem weight_le_of_weightList {n w : ℕ} {L : List (NQubitPauliGroupElement n)}
    (h : (L.all fun g => decide (weightList g ≤ w)) = true) : ∀ g ∈ L, weight g ≤ w :=
  fun g hg =>
  (weight_eq_weightList g).trans_le (by simpa using List.all_eq_true.mp h g hg)

end NQubitPauliGroupElement

end Quantum
