module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OrientedFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.AxisHierarchy
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.RealFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

/-- A periodic spin-half chain with three distinct nonzero principal exchanges
and zero field has mutually commuting Hermitian local charges of unbounded
exact range. -/
public theorem periodicXYZZeroField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xyzZeroField where
  nonempty := NoHigherLocalCharges.periodicXYZZeroField.nonempty
  applicable := NoHigherLocalCharges.periodicXYZZeroField.applicable
  satisfies p hp := by
    obtain ⟨O,x,y,t,orth,orient,shape,field,hx,hy,ht,chart⟩ := XYZZeroField.exists_frame p hp
    apply satisfies_in_oriented_frame p O orth orient
    exact XYZZeroField.standard_satisfies _ x y t shape field hx hy ht chart

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
