module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.UniqueRing
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.UniquePair
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.BondRows

/-! Strict two-local uniqueness on the periodic ring with an arbitrary uniform field. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor XYZZeroField

private theorem couplings_ne_zero {p : Parameters} (rank : 0 < p.J.rank) : couplings p ≠ 0 := by
  obtain ⟨i, j, h⟩ := rank_pos_iff_entry.mp rank
  intro zero
  have entry := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℂ => M i j) zero
  exact h (by simpa [couplings] using entry)

/-- For distinct left and right null lines the only strict two-site solutions are the
complex multiples of the translated exchange. This includes position-dependent candidates. -/
public theorem twoLocalUnique {p : Parameters} (hp : rankTwoDifferentKernels p) :
    HokkyoNonintegrability.TwoLocalUnique (periodic.family p) (bondDensity p) := by
  apply twoLocalUnique_of_adjacent_proportional p (couplings_ne_zero (by rw [hp.1]; decide))
  intro N hN Q localQ comm s
  exact eq_smul_pair hp _ _ (pair_equation hN p localQ comm s)

/-- Invertibility of the exchange gives the same uniqueness at every field. -/
public theorem twoLocalUnique_of_det {p : Parameters} (hd : p.J.det ≠ 0) :
    HokkyoNonintegrability.TwoLocalUnique (periodic.family p) (bondDensity p) := by
  have invertible : (couplings p).det ≠ 0 := by
    change (Complex.ofRealHom.mapMatrix p.J).det ≠ 0
    rw [← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hd
  apply twoLocalUnique_of_adjacent_proportional p (couplings_ne_zero (by
    rw [Matrix.rank_of_det_ne_zero hd]; decide))
  intro N hN Q localQ comm s
  exact eq_smul_pair_of_det invertible _ _ (pair_equation hN p localQ comm s)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
