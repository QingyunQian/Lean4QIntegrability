module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.Criterion
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.NativeOpen
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.TopDrop

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

/-- At every rank-one nonsymmetric exchange with a nonzero in-plane field
component, periodic locally conserved operators of any fixed range reduce
to range two on sufficiently long rings, including site-dependent charges. -/
public theorem periodicChiralRankOneInPlaneField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.chiralRankOneInPlaneField := by
  apply claim_of_canonical_drop
  intro N n size c d s t g _ hd hs Q charge
  apply drop_of_reverse_zero size c d s t g hd.ne' hs Q charge
  exact reverse_zero size c d s t g hd.ne' hs Q charge.2 charge.1

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
