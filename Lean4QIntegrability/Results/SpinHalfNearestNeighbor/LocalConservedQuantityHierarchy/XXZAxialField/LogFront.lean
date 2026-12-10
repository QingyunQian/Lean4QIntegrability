module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.MagnonBand
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.WeightedLogFront

/-! Exact forward single-flip amplitudes for the finite logarithm of the
regular-point normalized physical six-vertex transfer. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin oneFlip hopDistance)

/-- The formal series at z=1 of the right-normalized six-vertex transfer. -/
noncomputable def transferSeries (q : ℂ) (N : ℕ) : PowerSeries (Op Spin (Fin N)) :=
  PowerSeries.mk (transferCoeff q N)

/-- The finite order-k coefficient of the logarithm of the actual transfer series. -/
noncomputable def logCoeff (q : ℂ) (N k : ℕ) : Op Spin (Fin N) :=
  XXX.finiteLogCoeff (transferSeries q N) k

/-- At every cyclic starting position the first possible forward hop in the
order-k logarithm carries precisely the factor 1/k from the logarithm. -/
theorem logCoeff_front {N k : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (pos : 0 < k)
    (room : 2 * k < N) (i j : Fin N) (dist : hopDistance i j = k) :
    logCoeff q N k (oneFlip i) (oneFlip j) = (2 * q / (q ^ 2 - 1)) ^ k / (k : ℂ) :=
  XXX.weighted_log_front _ _ pos room (fun t ht => transfer_tail_band q hq (by omega)) i j dist

/-- A nonzero nondegenerate spectral anisotropy gives logarithmic charges of
strictly increasing lower range, also on the smallest odd ring of size 2k+1. -/
theorem logCoeff_not_mem_range {N k : ℕ} (q : ℂ) (nonzero : q ≠ 0) (hq : q ^ 2 - 1 ≠ 0)
    (pos : 0 < k) (room : 2 * k < N) : logCoeff q N k ∉ Chain.rangeLE Spin .periodic N k := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨k, by omega⟩
  have front := logCoeff_front q hq pos room i j (by simp [hopDistance, i, j])
  intro localQ
  have zero := XXX.oneFlip_entry_zero_of_local i j (show 0 < k from pos)
    (show k ≤ k - 0 by omega) (show k ≤ N - (k - 0) by omega) localQ
  have w := div_ne_zero (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) nonzero) hq
  exact div_ne_zero (pow_ne_zero _ w) (Nat.cast_ne_zero.mpr pos.ne') (front.symm.trans zero)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
