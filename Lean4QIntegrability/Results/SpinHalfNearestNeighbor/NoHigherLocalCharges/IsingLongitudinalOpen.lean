module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.OpenFree
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingLongitudinalOpen

/-! The open Ising chain in a longitudinal field with free ends fails `NoHigherLocalCharges`,
immediately from the verified commuting string hierarchy and the open-chain exclusion theorem. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

/-- The open Ising chain in a longitudinal field with free ends does not satisfy
`NoHigherLocalCharges`. -/
public theorem openFreeIsingLongitudinal :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.openFree.isingLongitudinal :=
  Claim.excludeOn LocalConservedQuantityHierarchy.openFreeIsingLongitudinal
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.openFree
    (fun _ _ => trivial)
    fun p hp => LocalConservedQuantityHierarchy.openFreeIsingLongitudinal.applicable p hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
