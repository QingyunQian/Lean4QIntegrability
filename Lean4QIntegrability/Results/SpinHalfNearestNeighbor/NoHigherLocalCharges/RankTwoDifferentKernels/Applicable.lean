module

import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Unique
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.HokkyoDensity
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Injective
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Translation

/-! Hokkyo applicability on the periodic ring with an arbitrary uniform field. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor HokkyoNonintegrability

private theorem applicable_of_unique {p : Parameters} (rank : 2 ≤ p.J.rank)
    (unique : TwoLocalUnique (periodic.family p) (bondDensity p)) :
    Applicable (periodic.family p) := by
  refine ⟨le_rfl, fun m => ⟨max 2 m, (show 2 ≤ max 2 m from le_max_left _ _), le_max_right _ _⟩, ?_,
    hokkyoDensity p, bondDensity p, hokkyoDensity_isBondDensity p, hokkyoDensity_isStrictPart p,
    injectiveInteraction_of_rank rank, unique⟩
  intro N hN
  refine ⟨hamiltonian_isHermitian _ _ _, ?_⟩
  rw [← (hokkyoDensity_isBondDensity p).2 N hN (show 2 ≤ N from hN)]
  exact translationInvariant_sum _ _

/-- Distinct left and right null lines at rank two ensure every Hokkyo scope hypothesis. -/
public theorem applicable {p : Parameters} (hp : rankTwoDifferentKernels p) :
    Applicable (periodic.family p) :=
  applicable_of_unique hp.1.ge (twoLocalUnique hp)

/-- An invertible exchange with any uniform field also satisfies the scope hypotheses. -/
public theorem applicable_of_det {p : Parameters} (hd : p.J.det ≠ 0) :
    Applicable (periodic.family p) :=
  applicable_of_unique (by rw [rank_three_iff_det_ne_zero.mpr hd]; decide) (twoLocalUnique_of_det hd)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
