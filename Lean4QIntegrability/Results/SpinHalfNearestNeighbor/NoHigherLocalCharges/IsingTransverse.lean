module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse

/-! The periodic transverse-field Ising chain has a local conserved quantity beyond its
interaction range.

The subdomain has a hierarchy of commuting local conserved quantities
(`LocalConservedQuantityHierarchy.periodicIsingTransverse`), and such a hierarchy excludes
`NoHigherLocalCharges` on every chain family in the scope of both criteria. The two criteria
have the same scope, so the scope proved with the hierarchy is the scope needed here.

The quantity behind the exclusion is the first one of the hierarchy. With the exchange along
X and the field along Z it is `∑_j (X_j Z_{j+1} Y_{j+2} - Y_j Z_{j+1} X_{j+2})` up to sign,
of exact range three on every ring of at least six sites. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

/-- The periodic transverse-field Ising chain does not satisfy `NoHigherLocalCharges`: its
hierarchy of commuting local conserved quantities starts above the interaction range. -/
public theorem periodicIsingTransverse :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.isingTransverse :=
  Claim.excludeOn LocalConservedQuantityHierarchy.periodicIsingTransverse
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic
    (fun _ _ => trivial)
    -- `NoHigherLocalCharges.Applicable` and `LocalConservedQuantityHierarchy.Applicable`
    -- unfold to the same four conditions.
    fun p hp => LocalConservedQuantityHierarchy.periodicIsingTransverse.applicable p hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
