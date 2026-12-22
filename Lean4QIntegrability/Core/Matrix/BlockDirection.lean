module

public import Lean4QIntegrability.Core.Matrix.BandDecay

/-! # Banded directions with an input and output cutoff -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {E : Matrix ι ι ℂ}
variable {n b : ℕ} {P : Fin n → Matrix ι ι ℂ} {t : ℝ}

private theorem weight_block (hP : BlockResolution P) (X : Matrix ι ι ℂ)
    (t : ℝ) (i j : Fin n) :
    P i * (bandWeight P t * X * bandWeight P (-t)) * P j =
      Real.exp (t * ((i.val : ℝ) - j.val)) • (P i * X * P j) := by
  rw [← mul_assoc (P i), ← mul_assoc (P i), mul_assoc (P i * bandWeight P t * X),
    hP.mul_bandWeight, hP.bandWeight_mul, smul_mul_assoc, smul_mul_assoc,
    mul_smul_comm, smul_smul, ← Real.exp_add, neg_mul, ← sub_eq_add_neg, ← mul_sub]

/-- An exponential weight only costs the bandwidth and the size of a
single term. The number and ranks of the blocks are arbitrary. -/
theorem Banded.norm_conjugate_le (h : Banded P b E) (hP : BlockResolution P)
    (t : ℝ) : ‖bandWeight P t * E * bandWeight P (-t)‖ ≤
      (2 * (b : ℝ) + 1) * (Real.exp (|t| * b) * ‖E‖) := by
  have hh : Banded P b (bandWeight P t * E * bandWeight P (-t)) := by
    intro i j far
    rw [weight_block hP, h i j far, smul_zero]
  apply hh.norm_le hP (by positivity)
  intro i j
  by_cases far : b < Nat.dist i.val j.val
  · rw [hh i j far, norm_zero]
    positivity
  have distance : |(i.val : ℝ) - j.val| ≤ b := by
    unfold Nat.dist at far
    rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
    exact ⟨by exact_mod_cast (show i.val ≤ b + j.val by omega),
      by exact_mod_cast (show j.val ≤ b + i.val by omega)⟩
  rw [weight_block hP, norm_smul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  refine mul_le_mul (Real.exp_le_exp.mpr ?_) (hP.block_norm_le i j E)
    (norm_nonneg _) (Real.exp_pos _).le
  apply (le_abs_self _).trans
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left distance (abs_nonneg _)

/-- An operator supported above a cutoff, with bounded norm and bandwidth. -/
structure BlockDirection (P : Fin n → Matrix ι ι ℂ) (b d : ℕ) (C : ℝ)
    (E : Matrix ι ι ℂ) : Prop where
  banded : Banded P b E
  norm_le : ‖E‖ ≤ C
  input : ∀ i, i.val < d → E * P i = 0
  output : ∀ i, i.val < d → P i * E = 0

variable {d : ℕ} {C : ℝ}

theorem BlockDirection.adjoint (a : BlockDirection P b d C E)
    (hP : BlockResolution P) : BlockDirection P b d C (star E) := by
  refine ⟨a.banded.conjTranspose hP, (norm_star _).le.trans a.norm_le, ?_, ?_⟩
  · intro i hi
    simpa only [star_mul, (hP.hermitian _).isSelfAdjoint.star_eq, star_zero] using
      congrArg star (a.output i hi)
  intro i hi
  simpa only [star_mul, (hP.hermitian _).isSelfAdjoint.star_eq, star_zero] using
    congrArg star (a.input i hi)

theorem BlockDirection.norm_right_le (a : BlockDirection P b d C E)
    (hP : BlockResolution P) (ht : 0 ≤ t) :
    ‖E * bandWeight P (-t)‖ ≤ Real.exp (-t * d) * C := by
  refine (hP.norm_mul_bandWeight_neg_le E ht d ?_).trans
    (mul_le_mul_of_nonneg_left a.norm_le (Real.exp_pos _).le)
  rw [Finset.mul_sum]
  exact Finset.sum_eq_zero fun i hi => a.input i (Finset.mem_filter.mp hi).2

end
end Lean4QIntegrability.MatrixPath
