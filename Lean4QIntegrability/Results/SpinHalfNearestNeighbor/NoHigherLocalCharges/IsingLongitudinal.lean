module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingLongitudinal

/-! The periodic Ising chain in a longitudinal field has a local conserved quantity beyond
its interaction range.

The subdomain has a hierarchy of commuting local conserved quantities
(`LocalConservedQuantityHierarchy.periodicIsingLongitudinal`), and such a hierarchy excludes
`NoHigherLocalCharges` on every chain family in the scope of both criteria. The two criteria
have the same scope, so the scope proved with the hierarchy is the scope needed here.

The quantity behind the exclusion is the first one of the hierarchy: the product of the
exchange-axis component over three neighbouring sites, of exact range three on every ring of
at least six sites. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

/-- The periodic Ising chain in a longitudinal field does not satisfy `NoHigherLocalCharges`:
its hierarchy of commuting strings starts above the interaction range. -/
public theorem periodicIsingLongitudinal :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.isingLongitudinal :=
  Claim.excludeOn LocalConservedQuantityHierarchy.periodicIsingLongitudinal
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic
    (fun _ _ => trivial)
    -- `NoHigherLocalCharges.Applicable` and `LocalConservedQuantityHierarchy.Applicable`
    -- unfold to the same four conditions.
    fun p hp => LocalConservedQuantityHierarchy.periodicIsingLongitudinal.applicable p hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
