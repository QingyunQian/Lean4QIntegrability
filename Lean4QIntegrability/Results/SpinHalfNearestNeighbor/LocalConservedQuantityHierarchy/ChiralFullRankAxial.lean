module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial.RealFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OrientedFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- A normal nonsymmetric full-rank exchange and a field along its skew
axis admit Hermitian, mutually commuting local charges of unbounded exact range. -/
public theorem periodicChiralFullRankAxial :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.chiralFullRankAxial where
  nonempty := NoHigherLocalCharges.periodicChiralFullRankAxial.nonempty
  applicable := NoHigherLocalCharges.periodicChiralFullRankAxial.applicable
  satisfies p hp := by
    obtain ⟨O,x,d,K,b,orth,orient,hd,shape⟩ := ChiralFullRankAxial.exists_frame p hp
    apply satisfies_in_oriented_frame p O orth orient
    rw [shape]
    exact ChiralFullRankAxial.chiralAxis_satisfies x d K b hd

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
