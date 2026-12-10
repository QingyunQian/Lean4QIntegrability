module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.MagnonFront
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterLog

/-! A geometric weight on each directed hopping front multiplies along the
unique path of maximal displacement. Rescaling the scalar generating variable
keeps this weight through every noncommutative product in the logarithm. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open PowerSeries

private theorem weighted_power_band {N k : ℕ} (F : PowerSeries (Op Spin (Fin N))) (w : ℂ)
    (room : 2 * k < N)
    (tail : ∀ t, t ≤ k → HopBand (coeff t (F - 1)) t (if t = 0 then 0 else w ^ t))
    (r : ℕ) : ∀ t, t ≤ k → HopBand (coeff t ((F - 1) ^ r)) t
      (coeff t ((rescale w frontTail) ^ r)) := by
  induction r with
  | zero =>
    intro t _
    simpa only [pow_zero] using hopBand_unit_coeff N t
  | succ r ih =>
    intro t ht
    rw [pow_succ', pow_succ', coeff_mul, coeff_mul]
    apply HopBand.sum
    rintro ⟨a, b⟩ mem
    have ab : a + b = t := Finset.mem_antidiagonal.mp mem
    subst t
    have h : HopBand (coeff a (F - 1)) a (coeff a (rescale w frontTail)) := by
      rw [coeff_rescale, frontTail_coeff]
      by_cases z : a = 0 <;> simpa [z] using tail a (by omega)
    exact h.mul (by omega) (ih b (by omega))

/-- If all positive Taylor orders through k have a common per-step weight w,
the forward hop of the kth logarithm coefficient has amplitude w^k/k. -/
public theorem weighted_log_front {N k : ℕ} (F : PowerSeries (Op Spin (Fin N))) (w : ℂ)
    (hk : 0 < k) (room : 2 * k < N)
    (tail : ∀ t, t ≤ k → HopBand (coeff t (F - 1)) t (if t = 0 then 0 else w ^ t))
    (i j : Fin N) (dist : hopDistance i j = k) :
    finiteLogCoeff F k (oneFlip i) (oneFlip j) = w ^ k / (k : ℂ) := by
  unfold finiteLogCoeff
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [div_eq_mul_inv, ← front_log_sum k hk, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro r _
  rw [(weighted_power_band F w room tail (r + 1) k le_rfl).front i j dist,
    ← map_pow (rescale w), coeff_rescale]
  ring

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
