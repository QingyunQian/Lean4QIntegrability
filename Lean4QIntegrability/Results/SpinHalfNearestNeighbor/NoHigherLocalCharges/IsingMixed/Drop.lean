module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.TopRow

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

/-- At every range at least three, all maximal-length Pauli coefficients
vanish. The size estimate leaves room for the open probe window. -/
theorem dropAt {p : AxisParameters} (hp : nonzeroCouplings p) {N k} (hk : 2 ≤ k)
    (hN : 2 * (k + 1) + 3 ≤ N) : ∀ Q,
    Chain.IsLocalCharge .periodic (k + 1) (axisHamiltonian .periodic p N) Q →
      Q ∈ Chain.rangeLE (Fin 2) .periodic N k := by
  obtain ⟨n,rfl⟩ : ∃ n, k=n+2 := ⟨k-2, by omega⟩
  intro Q hQ
  apply reduce_of_top_zero (by omega) hQ.1
  intro s v l r
  by_cases eq : v=pureWord n .Z .Z
  · rw [eq]; exact doubleZ_exceptional_zero hN p hp hQ s
  · exact top_other_zero hN p hp hQ s v l r eq

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
