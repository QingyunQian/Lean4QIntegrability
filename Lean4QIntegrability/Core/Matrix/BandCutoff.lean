module

public import Lean4QIntegrability.Core.Matrix.BlockSchur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Linear cutoffs on a finite block resolution

The weight is one at block zero and zero from the cutoff onwards.
Its slope controls the change under conjugation by a banded matrix
with a banded inverse. -/

namespace Lean4QIntegrability.MatrixPath

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n N b r : ℕ}
variable {P : Fin n → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {K : ℝ}

local notation (name := cutoffAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)

/-- Linear cutoff before label `N`. The support assertion uses `0 < N`. -/
@[expose] public noncomputable def bandCutoff (P : Fin n → Matrix ι ι ℂ) (N : ℕ) : Matrix ι ι ℂ :=
  ∑ i, max (0 : ℝ) (1 - (i.val : ℝ) / N) • P i

private theorem weight_le_one (i N : ℕ) : max (0 : ℝ) (1 - (i : ℝ) / N) ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

public theorem BlockResolution.mul_bandCutoff (hP : BlockResolution P) (N : ℕ)
    (i : Fin n) :
    P i * bandCutoff P N = max (0 : ℝ) (1 - (i.val : ℝ) / N) • P i := by
  rw [bandCutoff, Finset.mul_sum, Finset.sum_eq_single i]
  · rw [mul_smul_comm, hP.mul_self]
  · intro j _ ne
    rw [mul_smul_comm, hP.mul, ite_eq_right ne.symm, smul_zero]
  · simp

public theorem BlockResolution.bandCutoff_mul (hP : BlockResolution P) (N : ℕ)
    (i : Fin n) :
    bandCutoff P N * P i = max (0 : ℝ) (1 - (i.val : ℝ) / N) • P i := by
  rw [bandCutoff, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, hP.mul_self]
  · intro j _ ne
    rw [smul_mul_assoc, hP.mul, ite_eq_right ne, smul_zero]
  · simp

public theorem BlockResolution.bandCutoff_hermitian (hP : BlockResolution P) (N : ℕ) :
    (bandCutoff P N).IsHermitian := by
  rw [bandCutoff, Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ =>
    ((hP.hermitian i).smul (IsSelfAdjoint.all (max (0 : ℝ) (1 - (i.val : ℝ) / N)))).eq

public theorem BlockResolution.mul_bandCutoff_eq_zero (hP : BlockResolution P)
    (hN : 0 < N) {i : Fin n} (hi : N ≤ i.val) :
    P i * bandCutoff P N = 0 := by
  have h : 1 ≤ (i.val : ℝ) / N :=
    (one_le_div (by exact_mod_cast hN : 0 < (N : ℝ))).mpr (by exact_mod_cast hi)
  rw [hP.mul_bandCutoff, max_eq_left (sub_nonpos.mpr h), zero_smul]

/-- The image lies in the sum of blocks with labels strictly below the cutoff. -/
public theorem BlockResolution.bandCutoff_range (hP : BlockResolution P) (hN : 0 < N) :
    (∑ i : Fin n with i.val < N, P i) * bandCutoff P N = bandCutoff P N := by
  rw [Finset.sum_mul]
  have eq : (∑ i : Fin n, P i * bandCutoff P N) = bandCutoff P N := by
    rw [← Finset.sum_mul, hP.sum, Matrix.one_mul]
  refine Eq.trans ?_ eq
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro i hi out
  exact hP.mul_bandCutoff_eq_zero hN (le_of_not_gt fun lt =>
    out (Finset.mem_filter.mpr ⟨hi, lt⟩))

public theorem BlockResolution.norm_bandCutoff_le_one (hP : BlockResolution P) (N : ℕ) :
    ‖bandCutoff P N‖ ≤ 1 := by
  have diag : Banded P 0 (bandCutoff P N) := by
    intro i j far
    have ne : i ≠ j := by rintro rfl; simp at far
    rw [hP.mul_bandCutoff, smul_mul_assoc, hP.mul, ite_eq_right ne, smul_zero]
  have bound (i j : Fin n) : ‖P i * bandCutoff P N * P j‖ ≤ 1 := by
    rw [hP.mul_bandCutoff, smul_mul_assoc, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (le_max_left _ _)]
    refine (mul_le_of_le_one_left (norm_nonneg _) (weight_le_one _ _)).trans ?_
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_left (norm_nonneg _)
      (hP.norm_le_one _)).trans (hP.norm_le_one _))
  simpa using diag.norm_le hP zero_le_one bound

private theorem mul_action (M Q : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι) :
    T (M * Q) z = T M (T Q z) := by rw [map_mul]; rfl

public theorem BlockResolution.bandCutoff_range_apply (hP : BlockResolution P) (hN : 0 < N)
    (x : EuclideanSpace ℂ ι) :
    T (∑ i : Fin n with i.val < N, P i) (T (bandCutoff P N) x) = T (bandCutoff P N) x := by
  rw [← mul_action, hP.bandCutoff_range hN]

/-- A vector supported up to radius `r` changes by at most `r / N` in relative norm. -/
public theorem BlockResolution.norm_bandCutoff_sub_le (hP : BlockResolution P)
    (N : ℕ) {x : EuclideanSpace ℂ ι} (hx : ∀ i : Fin n, r < i.val → T (P i) x = 0) :
    ‖T (bandCutoff P N) x - x‖ ≤ ((r : ℝ) / N) * ‖x‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow,
    ← hP.sum_norm_sq, ← hP.sum_norm_sq x, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have eq : T (P i) (T (bandCutoff P N) x - x) =
      (max (0 : ℝ) (1 - (i.val : ℝ) / N) - 1) • T (P i) x := by
    rw [map_sub, ← mul_action, hP.mul_bandCutoff, ← Complex.coe_smul,
      map_smul, _root_.smul_apply, Complex.coe_smul, sub_smul, one_smul]
  rw [eq, ← mul_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  by_cases far : r < i.val
  · rw [hx i far, smul_zero, norm_zero, mul_zero]
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr (weight_le_one _ _))]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  have le := div_le_div_of_nonneg_right
    (show (i.val : ℝ) ≤ r by exact_mod_cast le_of_not_gt far) (Nat.cast_nonneg (α := ℝ) N)
  linarith only [le, le_max_right (0 : ℝ) (1 - (i.val : ℝ) / N)]

public theorem BlockResolution.norm_bandCutoff_sub_le_of_fixed (hP : BlockResolution P)
    (N : ℕ) {x : EuclideanSpace ℂ ι}
    (hx : T (∑ i : Fin n with i.val ≤ r, P i) x = x) :
    ‖T (bandCutoff P N) x - x‖ ≤ ((r : ℝ) / N) * ‖x‖ := by
  apply hP.norm_bandCutoff_sub_le
  intro i hi
  have e : P i * (∑ j : Fin n with j.val ≤ r, P j) = 0 := by
    rw [Finset.mul_sum]
    refine Finset.sum_eq_zero fun j hj => ?_
    have ne : i ≠ j := fun eq => (not_le.mpr hi) (eq.symm ▸ (Finset.mem_filter.mp hj).2)
    rw [hP.mul, ite_eq_right ne]
  rw [← hx, ← mul_action, e, map_zero, _root_.zero_apply]

private noncomputable def cutoffTerm (P : Fin n → Matrix ι ι ℂ) (A : Matrix ι ι ℂ)
    (N : ℕ) (j : Fin n) : Matrix ι ι ℂ :=
  max (0 : ℝ) (1 - (j.val : ℝ) / N) • (A * P j * A⁻¹) -
    bandCutoff P N * (A * P j * A⁻¹)

private theorem cutoffTerm_sum (hP : BlockResolution P) (unit : IsUnit A) (N : ℕ) :
    ∑ j, cutoffTerm P A N j = A * bandCutoff P N * A⁻¹ - bandCutoff P N := by
  have res : ∑ j, A * P j * A⁻¹ = 1 := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hP.sum, mul_one]
    exact Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp unit)
  simp only [cutoffTerm, Finset.sum_sub_distrib]
  rw [← Finset.mul_sum, res, Matrix.mul_one, bandCutoff, Finset.mul_sum, Finset.sum_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => by rw [mul_smul_comm, smul_mul_assoc]

private theorem cutoffTerm_block (hP : BlockResolution P) (A : Matrix ι ι ℂ)
    (N : ℕ) (r i j : Fin n) :
    P i * cutoffTerm P A N r * P j =
      (max (0 : ℝ) (1 - (r.val : ℝ) / N) - max 0 (1 - (i.val : ℝ) / N)) •
        (P i * (A * P r * A⁻¹) * P j) := by
  rw [cutoffTerm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
    ← mul_assoc (P i) (bandCutoff P N), hP.mul_bandCutoff,
    smul_mul_assoc, smul_mul_assoc, sub_smul]

private theorem cutoffTerm_far (hP : BlockResolution P) (forward : Banded P b A)
    (back : Banded P b A⁻¹) (N : ℕ) (r i j : Fin n)
    (far : b < Nat.dist i.val r.val ∨ b < Nat.dist r.val j.val) :
    P i * cutoffTerm P A N r * P j = 0 := by
  rw [cutoffTerm_block hP]
  rcases far with hi | hj
  · rw [← mul_assoc (P i), ← mul_assoc (P i), forward i r hi, zero_mul, zero_mul, smul_zero]
  · rw [mul_assoc (P i), mul_assoc A, mul_assoc A,
      back r j hj, mul_zero, mul_zero, smul_zero]

private theorem cutoff_lipschitz (N : ℕ) {i j : ℕ} (near : Nat.dist i j ≤ b) :
    |max 0 (1 - (j : ℝ) / N) - max 0 (1 - (i : ℝ) / N)| ≤ (b : ℝ) / N := by
  have d : |(i : ℝ) - j| ≤ b := by
    unfold Nat.dist at near
    rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
    exact ⟨by exact_mod_cast (show i ≤ b + j by omega),
      by exact_mod_cast (show j ≤ b + i by omega)⟩
  rw [max_comm (0 : ℝ), max_comm (0 : ℝ)]
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_left, ← sub_div, abs_div, abs_of_nonneg (Nat.cast_nonneg (α := ℝ) N)]
  exact div_le_div_of_nonneg_right d (Nat.cast_nonneg N)

/-- Conjugating the cutoff by a banded invertible matrix changes it
by at most a constant times the slope of the cutoff. -/
public theorem BlockResolution.norm_conj_bandCutoff_sub_le (hP : BlockResolution P)
    (unit : IsUnit A) (forward : Banded P b A) (back : Banded P b A⁻¹)
    (hK : 0 ≤ K) (bound : ∀ j, ‖A * P j * A⁻¹‖ ≤ K) (hN : 0 < N) :
    ‖A * bandCutoff P N * A⁻¹ - bandCutoff P N‖ ≤
      (2 * (b : ℝ) + 1) ^ 2 * K * b / N := by
  rw [← cutoffTerm_sum hP unit, mul_assoc, mul_div_assoc, mul_div_assoc, mul_comm K]
  refine hP.norm_sum_le_of_support (by positivity) ?_ (cutoffTerm_far hP forward back N)
  intro r i j
  by_cases far : b < Nat.dist i.val r.val
  · rw [cutoffTerm_far hP forward back N r i j (.inl far), norm_zero]
    positivity
  rw [cutoffTerm_block hP, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (cutoff_lipschitz N (le_of_not_gt far))
    ((hP.block_norm_le _ _ _).trans (bound r)) (norm_nonneg _) (by positivity)

end Lean4QIntegrability.MatrixPath
