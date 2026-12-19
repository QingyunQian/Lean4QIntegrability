module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

/-! The periodic mixed-field Ising chain has no hierarchy of commuting local conserved
quantities.

The subdomain satisfies `NoHigherLocalCharges` (`NoHigherLocalCharges.periodicIsingMixed`),
and a hierarchy excludes that on every chain family in the scope of both criteria. The two
criteria have the same scope, so the scope proved there is the scope needed here.

In the terms of the hierarchy: its first quantity would have one exact range `k > 2` on every
sufficiently long ring, and on the rings of at least `2 k + 3` sites the absence result rules
out a conserved quantity of that range. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- The periodic mixed-field Ising chain does not satisfy `LocalConservedQuantityHierarchy`:
it has no local conserved quantity beyond its interaction range to start a hierarchy. -/
public theorem periodicIsingMixed :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.isingMixed :=
  Claim.excludeOn NoHigherLocalCharges.periodicIsingMixed
    Relations.LocalConservedQuantityHierarchyExcludesNoHigherLocalCharges.periodic.symm
    (fun _ _ => trivial)
    -- `LocalConservedQuantityHierarchy.Applicable` and `NoHigherLocalCharges.Applicable`
    -- unfold to the same four conditions.
    fun p hp => NoHigherLocalCharges.periodicIsingMixed.applicable p hp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
