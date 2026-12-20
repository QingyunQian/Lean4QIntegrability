module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.OpenFree
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.FreeSpinsOpen

/-! Free spins in a uniform field on an open chain with free ends fail `NoHigherLocalCharges`,
immediately from the verified commuting string hierarchy and the open-chain exclusion theorem. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

/-- Free spins in a uniform field on an open chain with free ends do not satisfy
`NoHigherLocalCharges`. -/
public theorem openFreeFreeSpins :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.freeSpins :=
  Claim.excludeOn LocalConservedQuantityHierarchy.openFreeFreeSpins
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree
    (fun _ _ => trivial)
    fun p hp => LocalConservedQuantityHierarchy.openFreeFreeSpins.applicable p hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
