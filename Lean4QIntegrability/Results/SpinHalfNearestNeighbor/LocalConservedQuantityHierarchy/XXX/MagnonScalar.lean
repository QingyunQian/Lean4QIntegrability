module

public import Mathlib.RingTheory.PowerSeries.WellKnown
public import Mathlib.Basic.Complex.Basic
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The leading single-spin-flip amplitude of the logarithm is the scalar
coefficient of log(1 + X/(1-X)). -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open PowerSeries

/-- The generating series for the nonconstant leading amplitudes. -/
noncomputable def frontTail : PowerSeries ℂ := X * (invOneSubPow ℂ 1).val

theorem frontTail_coeff (k : ℕ) :
    coeff k frontTail = if k = 0 then 0 else 1 := by
  cases k with
  | zero => simp [frontTail]
  | succ k =>
    rw [frontTail, ← pow_one (X : PowerSeries ℂ), coeff_X_pow_mul']
    simp [invOneSubPow_val_succ_eq_mk_add_choose]

private theorem frontTail_pow_coeff {k r : ℕ} (h : r < k) :
    coeff k (frontTail ^ (r + 1)) = ((k - 1).choose r : ℂ) := by
  have invPow : ((invOneSubPow ℂ 1).val) ^ (r + 1) = (invOneSubPow ℂ (r + 1)).val := by
    rw [← Units.val_pow_eq_pow_val, invOneSubPow_eq_inv_one_sub_pow, pow_one,
      ← invOneSubPow_eq_inv_one_sub_pow]
  rw [frontTail, mul_pow, invPow, coeff_X_pow_mul', ite_eq_left (by omega),
    invOneSubPow_val_succ_eq_mk_add_choose, coeff_mk, show r + (k - (r + 1)) = k - 1 by omega]

/-- At positive degree k the logarithmic weights of all ordered compositions sum to 1/k. -/
theorem front_log_sum (k : ℕ) (hk : 0 < k) :
    (∑ r ∈ Finset.range k, ((-1 : ℂ) ^ r / (r + 1)) * coeff k (frontTail ^ (r + 1))) =
      (k : ℂ)⁻¹ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have alt : (∑ r ∈ Finset.range ((n + 1) + 1), (-1 : ℂ) ^ r * ((n + 1).choose r : ℂ)) = 0 := by
    exact_mod_cast Int.alternating_sum_range_choose_of_ne (n := n + 1) (by omega)
  rw [Finset.sum_range_succ'] at alt
  simp only [pow_zero, Nat.choose_zero_right, Nat.cast_one, mul_one, pow_succ,
    mul_neg_one, neg_mul, Finset.sum_neg_distrib] at alt
  have nz : ((n + 1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
  apply mul_left_cancel₀ nz
  rw [mul_inv_cancel₀ nz, Finset.mul_sum]
  calc
    _ = ∑ r ∈ Finset.range (n + 1), (-1 : ℂ) ^ r * ((n + 1).choose (r+1) : ℂ) := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [frontTail_pow_coeff (Finset.mem_range.mp hr)]
      have bin : ((n : ℂ) + 1) * (n.choose r : ℂ) = ((n+1).choose (r+1) : ℂ) * (r+1) := by
        exact_mod_cast Nat.add_one_mul_choose_eq n r
      simp only [Nat.succ_sub_one, Nat.cast_add, Nat.cast_one]
      field_simp
      linear_combination bin
    _ = 1 := by linear_combination -alt

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
