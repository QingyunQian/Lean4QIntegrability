module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.MagnonBand
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.MagnonScalar

/-! The leading single-spin hop of a logarithmic charge on a finite periodic chain. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

private theorem hop_self {N : ℕ} (i : Fin N) : hopDistance i i = 0 := by simp [hopDistance]

private theorem hop_zero_iff {N : ℕ} (i j : Fin N) : hopDistance i j = 0 ↔ i = j := by
  constructor
  · intro h
    apply Fin.ext
    have := i.isLt
    unfold hopDistance at h
    split_ifs at h <;> omega
  · rintro rfl
    exact hop_self _

private theorem rotate_distance {N : ℕ} (j : Fin N) :
    hopDistance (finRotate N j) j = N - 1 ∧ hopDistance j (finRotate N j) ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
  by_cases last : j = Fin.last n
  · subst j
    rw [finRotate_last]
    simp only [hopDistance, Fin.val_zero, Fin.val_last, zero_le, ite_true, Nat.sub_zero]
    constructor
    · omega
    · by_cases z : n = 0
      · subst n
        decide
      · simp [show ¬n ≤ 0 by omega]
  · have step := Fin.val_lt_last last
    rw [finRotate_of_lt step]
    simp only [hopDistance]
    split_ifs <;> omega

private theorem zero_band (N k : ℕ) : HopBand (0 : Op Spin (Fin N)) k 0 :=
  ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩

private theorem one_band (N : ℕ) : HopBand (1 : Op Spin (Fin N)) 0 1 := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro i t outside
    simp [Ne.symm (outside i)]
  · intro i j far _
    have neq : i ≠ j := by rintro rfl; simp [hop_self] at far
    have states : oneFlip i ≠ oneFlip j := fun eq => by
      have := congrFun eq i
      simp [oneFlip, neq] at this
    simp [states]
  · intro i j eq
    obtain rfl := (hop_zero_iff i j).mp eq
    simp

/-- The constant unit series supplies the identity front at order zero and
zero fronts at every positive order. -/
theorem hopBand_unit_coeff (N k : ℕ) :
    HopBand (PowerSeries.coeff k (1 : PowerSeries (Op Spin (Fin N)))) k
      (PowerSeries.coeff k (1 : PowerSeries ℂ)) := by
  simp only [PowerSeries.coeff_one]
  split_ifs with h
  · subst k; exact one_band N
  · exact zero_band N k

private theorem tail_band {N k : ℕ} (room : 2 * k < N) :
    HopBand (PowerSeries.coeff k (transferSeries N - 1)) k (PowerSeries.coeff k frontTail) := by
  rw [map_sub, transferSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one, frontTail_coeff]
  by_cases zero : k = 0
  · subst k
    simpa [transferCoeff_zero N (by omega)] using zero_band N 0
  simp only [zero, ite_false, sub_zero]
  have positive : 0 < k := by omega
  refine ⟨transferCoeff_preservesOneFlip N k, ?_, ?_⟩
  · intro i j far back
    have ne : finRotate N j ≠ i := by
      rintro rfl
      have := (rotate_distance j).2
      omega
    change (normalizedPolynomial N _ _).coeff k = 0
    rw [oneFlip_polynomial, ite_eq_right ne, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]
  · intro i j front
    have ne : finRotate N j ≠ i := by
      rintro rfl
      have := (rotate_distance j).1
      omega
    change (normalizedPolynomial N _ _).coeff k = 1
    rw [oneFlip_polynomial, ite_eq_right ne, front]
    simp [Polynomial.coeff_X_pow_mul', Polynomial.coeff_zero_eq_eval_zero]

private theorem power_band {N : ℕ} (r k : ℕ) (room : 2 * k < N) :
    HopBand (PowerSeries.coeff k ((transferSeries N - 1) ^ r)) k
      (PowerSeries.coeff k (frontTail ^ r)) := by
  induction r generalizing k with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one]
    split_ifs with h
    · subst k
      exact one_band N
    · exact zero_band N k
  | succ r ih =>
    rw [pow_succ', pow_succ', PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply HopBand.sum
    rintro ⟨a,b⟩ mem
    have ab : a + b = k := Finset.mem_antidiagonal.mp mem
    subst k
    exact (tail_band (by omega)).mul room (ih b (by omega))

/-- The order-k logarithmic charge moves a spin k steps with amplitude 1/k. -/
theorem logCoeff_front {N k : ℕ} (hk : 0 < k) (room : 2 * k < N)
    (i j : Fin N) (dist : hopDistance i j = k) :
    logCoeff N k (oneFlip i) (oneFlip j) = (k : ℂ)⁻¹ := by
  unfold logCoeff
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← front_log_sum k hk]
  apply Finset.sum_congr rfl
  intro r _
  rw [(power_band (r + 1) k room).front i j dist]

/-- Every positive logarithmic order has range at least k+1 on sufficiently large rings. -/
theorem logCoeff_not_mem_range {N k : ℕ} (hk : 0 < k) (room : 2 * k < N) :
    logCoeff N k ∉ Chain.rangeLE Spin .periodic N k := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨k, by omega⟩
  have front := logCoeff_front hk room i j (by simp [hopDistance, i, j])
  intro localQ
  have zero := oneFlip_entry_zero_of_local i j (show 0 < k from hk)
    (show k ≤ k - 0 by omega) (show k ≤ N - (k - 0) by omega) localQ
  exact (inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')) (front.symm.trans zero)

private def realEntries {N : ℕ} (A : Op Spin (Fin N)) : Prop :=
  ∀ i j : Fin N, (starRingEnd ℂ) (A (oneFlip i) (oneFlip j)) = A (oneFlip i) (oneFlip j)

private theorem real_one (N : ℕ) : realEntries (1 : Op Spin (Fin N)) := by
  classical
  intro i j
  change (starRingEnd ℂ) (if oneFlip i = oneFlip j then 1 else 0) = (if oneFlip i = oneFlip j then 1 else 0)
  split_ifs <;> simp

private theorem real_coeff (N k : ℕ) : realEntries (transferCoeff N k) := by
  intro i j
  change (starRingEnd ℂ) ((normalizedPolynomial N (oneFlip i) (oneFlip j)).coeff k) =
    (normalizedPolynomial N (oneFlip i) (oneFlip j)).coeff k
  rw [← Polynomial.coeff_map, oneFlip_polynomial]
  split <;> simp

private theorem real_tail (N k : ℕ) : realEntries (PowerSeries.coeff k (transferSeries N - 1)) := by
  intro i j
  rw [map_sub, transferSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  split
  · simp only [Matrix.sub_apply, map_sub, real_coeff N k i j, real_one N i j]
  · simp [real_coeff N k i j]

private theorem real_power {N : ℕ} (r k : ℕ) (room : 2 * k < N) :
    realEntries (PowerSeries.coeff k ((transferSeries N - 1) ^ r)) := by
  induction r generalizing k with
  | zero =>
    simp only [pow_zero, PowerSeries.coeff_one]
    split
    · exact real_one N
    · intro i j
      exact map_zero _
  | succ r ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    intro i j
    simp only [Matrix.sum_apply, map_sum]
    apply Finset.sum_congr rfl
    rintro ⟨a,b⟩ mem
    have ab : a + b = k := Finset.mem_antidiagonal.mp mem
    let A := PowerSeries.coeff a (transferSeries N - 1)
    let B := PowerSeries.coeff b ((transferSeries N - 1) ^ r)
    have prod : (A * B) (oneFlip i) (oneFlip j) = ∑ l : Fin N, A (oneFlip i) (oneFlip l) * B (oneFlip l) (oneFlip j) :=
      congrFun (congrFun (oneFlip_mul A B (tail_band (by omega : 2 * a < N)).sector) i) j
    change (starRingEnd ℂ) ((A * B) (oneFlip i) (oneFlip j)) = _
    rw [prod, map_sum]
    apply Finset.sum_congr rfl
    intro l _
    dsimp only [A, B]
    rw [map_mul, real_tail N a i l, ih b (by omega) l j]

private theorem real_log {N k : ℕ} (room : 2 * k < N) : realEntries (logCoeff N k) := by
  intro i j
  simp only [logCoeff, Matrix.sum_apply, map_sum, Matrix.smul_apply, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro r _
  simp [real_power (r + 1) k room i j]

/-- A single phase, independent of chain length and order, produces self-adjoint
charges that retain the strict lower bound on their range. -/
theorem hermitianLogCoeff_not_mem_range {N k : ℕ} (hk : 0 < k) (room : 2 * k < N) :
    hermitianLogCoeff N k (1 + Complex.I) ∉ Chain.rangeLE Spin .periodic N k := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨k, by omega⟩
  have front := logCoeff_front hk room i j (by simp [hopDistance, i, j])
  intro localQ
  have zero := oneFlip_entry_zero_of_local i j (show 0 < k from hk)
    (show k ≤ k - 0 by omega) (show k ≤ N - (k - 0) by omega) localQ
  let w := logCoeff N k (oneFlip j) (oneFlip i)
  have realW : (starRingEnd ℂ) w = w := real_log room j i
  change (1 + Complex.I) * logCoeff N k (oneFlip i) (oneFlip j) +
    (starRingEnd ℂ) ((1 + Complex.I) * w) = 0 at zero
  rw [front, map_mul, realW] at zero
  have zReal := congrArg Complex.re zero
  have zImag := congrArg Complex.im zero
  have imagW := congrArg Complex.im realW
  simp [Complex.mul_re, Complex.mul_im] at zReal zImag imagW
  have nonzero : (k : ℝ)⁻¹ ≠ 0 := inv_ne_zero (Nat.cast_ne_zero.mpr hk.ne')
  exact nonzero (by linarith)


end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
