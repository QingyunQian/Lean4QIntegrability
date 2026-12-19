module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYNormalField.Charges
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYNormalField.Frame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYNormalField
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Hierarchy

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
open IsingTransverse

/-- For a symmetric rank-two exchange with a field normal to the exchange plane, the
periodic chain admits mutually commuting self-adjoint charges of every exact range
from three upwards. At range k the witness works on every ring of size at least 2k. -/
public theorem periodicXYNormalField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.xyNormalField where
  nonempty := NoHigherLocalCharges.periodicXYNormalField.nonempty
  applicable p hp := NoHigherLocalCharges.periodicXYNormalField.applicable p hp
  satisfies p hp := by
    obtain ⟨S, T, P, R, U, Jz, Jy, g, inv, hP, hR, hU, toZ, toX, toY, form⟩ :=
      XYNormalField.exists_normal_frame hp
    apply hierarchy_in_frame p _ S T P R U inv hP hR hU toZ toX toY form
    intro N n _ hn large h
    exact XYNormalField.axisCharge_commute_xy hn (by omega) h Jy Jz g

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
