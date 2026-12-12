module

public import Lean4QIntegrability.Tasks.Relations.HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity

/-! On periodic chains, `HokkyoNonintegrability` directly contradicts a self-adjoint local
conserved quantity of exact range three beyond a uniform size threshold, since its commutator with
the Hamiltonian vanishes and thus has range at most two. -/

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity

/-- On periodic chains, `HokkyoNonintegrability` and `ThreeLocalConservedQuantity` cannot both
hold in their common scope. -/
public theorem periodic :
    Tasks.Relations.HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity.periodic := by
  rintro H - ⟨-, unbounded, -, -⟩ - ⟨B₁, -, reduce⟩ ⟨B₂, -, hasCharge⟩
  obtain ⟨N, hN, large⟩ := unbounded (max B₁ B₂)
  obtain ⟨Q, -, ⟨rangeThree, comm⟩, notTwo⟩ := hasCharge N hN ((le_max_right B₁ B₂).trans large)
  have zeroComm : ⁅H.hamiltonian N hN, Q⁆ ∈ Chain.rangeLE (Fin H.dim) .periodic N 2 := by
    rw [comm.lie_eq]
    exact Submodule.zero_mem _
  exact notTwo (reduce N hN ((le_max_left B₁ B₂).trans large) Q rangeThree zeroComm)

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityExcludesThreeLocalConservedQuantity
