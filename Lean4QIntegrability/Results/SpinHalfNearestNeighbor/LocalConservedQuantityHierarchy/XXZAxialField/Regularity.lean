module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.RowDerivative
import Mathlib.Analysis.Matrix.Normed

/-! Regularity of the periodic six-vertex transfer. The single-marked rows give
the sum of oriented physical bonds, including both bonds on the two-site ring. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin Aux sitePermutation)
open scoped Matrix.Norms.Elementwise

private theorem shift_inverse {N : ℕ} (hN : 0 < N) : XXX.transfer N 0 * (XXX.transfer N 0)⁻¹ = 1 := by
  rw [XXX.transfer_zero_inv N hN, XXX.transfer_zero N hN, ← XXX.sitePermutation_mul]
  change sitePermutation (B := Spin) ((finRotate N)⁻¹ * finRotate N) = 1
  rw [inv_mul_cancel]
  exact Matrix.permMatrix_one (n := Fin N → Spin) (R := ℂ)

private theorem regular_value {N : ℕ} (hN : 0 < N) (q : ℂ) :
    transfer q N 1 = (q ^ 2 - 1) ^ N • XXX.transfer N 0 := by
  rw [transfer_one q N hN, XXX.transfer_zero N hN]

/-- At a nondegenerate regular point the inverse is the opposite shift, with
the reciprocal of all N local regularity factors. -/
theorem transfer_one_inv {N : ℕ} (hN : 0 < N) (q : ℂ) (hq : q ^ 2 ≠ 1) :
    (transfer q N 1)⁻¹ = ((q ^ 2 - 1) ^ N)⁻¹ • (XXX.transfer N 0)⁻¹ := by
  apply Matrix.inv_eq_right_inv
  rw [regular_value hN, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
    mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hq)), one_smul, shift_inverse hN]

/-- On every ring admitting a bond, the derivative inserts the regular two-spin
derivative once on each directed bond, followed by the regular translation. -/
theorem transfer_hasDerivAt_one {N : ℕ} (hN : 2 ≤ N) (q : ℂ) :
    HasDerivAt (transfer q N)
      ((q ^ 2 - 1) ^ (N - 1) •
        (Chain.translationSum .periodic hN (regularDerivative (0 : Fin 2) 1 q * XXX.swap 0 1) *
          XXX.transfer N 0)) 1 := by
  have d := transfer_hasDerivAt_marked q N
  simp_rw [markedTrace_eq hN] at d
  rw [← Finset.sum_mul] at d
  let B := regularDerivative (0 : Fin 2) 1 q * XXX.swap 0 1
  have sum : (∑ i : Fin N, Op.embed (Chain.shift ((finRotate N).symm i) hN) B) =
      Chain.translationSum .periodic hN B := (finRotate N).symm.sum_comp (fun j => Op.embed (Chain.shift j hN) B)
  rw [sum] at d
  exact d

/-- The right logarithmic derivative, multiplied by one local regularity factor,
is the oriented sum of the two-spin derivatives times the swap. -/
theorem logarithmic_derivative_one {N : ℕ} (hN : 2 ≤ N) (q : ℂ) (hq : q ^ 2 ≠ 1) :
    (q ^ 2 - 1) • (deriv (transfer q N) 1 * (transfer q N 1)⁻¹) =
      Chain.translationSum .periodic hN (regularDerivative (0 : Fin 2) 1 q * XXX.swap 0 1) := by
  have pos : 0 < N := by omega
  have d : deriv (transfer q N) 1 = (q ^ 2 - 1) ^ (N - 1) •
      (Chain.translationSum .periodic hN (regularDerivative (0 : Fin 2) 1 q * XXX.swap 0 1) *
        XXX.transfer N 0) := (transfer_hasDerivAt_one hN q).deriv
  rw [d, transfer_one_inv pos q hq,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_smul, Matrix.mul_assoc,
    shift_inverse pos, mul_one, ← pow_succ' (q ^ 2 - 1) (N - 1), Nat.sub_add_cancel (by omega : 1 ≤ N),
    mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hq)), one_smul]

/-- The right logarithmic derivative of the transfer commutes with the whole
spectral family on the same ring. -/
theorem logarithmic_derivative_commute {N : ℕ} (hN : 2 ≤ N) (q z : ℂ) (hq : q ^ 2 ≠ 1) :
    Commute (deriv (transfer q N) 1 * (transfer q N 1)⁻¹) (transfer q N z) := by
  let T := transfer q N 1
  let S := transfer q N z
  have pos : 0 < N := by omega
  have reg : T * T⁻¹ = 1 := by
    change transfer q N 1 * (transfer q N 1)⁻¹ = 1
    rw [transfer_one_inv pos q hq, regular_value pos, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, mul_inv_cancel₀ (pow_ne_zero _ (sub_ne_zero.mpr hq)), one_smul, shift_inverse pos]
  have rev := mul_eq_one_comm.mp reg
  have commute : Commute T S := transfer_commute q N 1 z
  have inv : Commute T⁻¹ S := by
    calc
      T⁻¹ * S = T⁻¹ * (S * T) * T⁻¹ := by rw [Matrix.mul_assoc, Matrix.mul_assoc, reg, mul_one]
      _ = S * T⁻¹ := by rw [← commute.eq, ← Matrix.mul_assoc, rev, one_mul]
  apply Commute.mul_left _ inv
  open scoped Matrix.Norms.Operator in
  have derivComm : Commute (deriv (transfer q N) 1) S := by
    have d := transfer_hasDerivAt_one hN q
    have left := d.mul_const S
    have right := d.const_mul S
    rw [show (fun v => transfer q N v * S) = (fun v => S * transfer q N v) from
      funext fun v => (transfer_commute q N v z).eq] at left
    have d' : deriv (transfer q N) 1 = (q ^ 2 - 1) ^ (N - 1) •
        (Chain.translationSum .periodic hN (regularDerivative (0 : Fin 2) 1 q * XXX.swap 0 1) *
          XXX.transfer N 0) := d.deriv
    rw [d']
    exact left.unique right
  exact derivComm

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
