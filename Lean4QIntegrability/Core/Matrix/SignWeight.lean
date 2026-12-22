module

public import Lean4QIntegrability.Core.Matrix.SignBound
import Lean4QIntegrability.Core.Matrix.ResolventFactor

/-! # Resolvent factors under a small relative perturbation -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H K W V : Matrix ι ι ℂ}

/-- An invertible change of coordinates with a controlled relative
perturbation of a Hermitian matrix. The weight need not be unitary. -/
structure SignWeight (H W : Matrix ι ι ℂ) : Prop where
  unit : IsUnit W
  small : ‖(CFC.sqrt (CFC.abs H))⁻¹ * (W * H * W⁻¹ - H) * (CFC.sqrt (CFC.abs H))⁻¹‖ ≤ 1 / 2

namespace SignWeight

theorem one (H : Matrix ι ι ℂ) : SignWeight H 1 := by
  exact ⟨isUnit_one, by simp⟩

theorem neg (w : SignWeight H W) : SignWeight (-H) W := by
  refine ⟨w.unit, ?_⟩
  rw [CFC.abs_neg, Matrix.mul_neg, Matrix.neg_mul, ← neg_sub', Matrix.mul_neg, Matrix.neg_mul,
    norm_neg]
  exact w.small

private theorem perturbed (w : SignWeight H W) (hu : IsUnit H) (u : ℝ) :
    ∃ J : Matrix ι ι ℂ, ‖J‖ ≤ 1 / 2 ∧
      W * signFactor H u * W⁻¹ - signFactor H u =
        (1 - u) • (CFC.sqrt (CFC.abs H) * J * CFC.sqrt (CFC.abs H)) := by
  let P := CFC.sqrt (CFC.abs H)
  have pu : IsUnit P.det := (isUnit_iff_isUnit_det P).mp
    (IsStrictlyPositive.sqrt _ (abs_posDef hu).isStrictlyPositive).isUnit
  refine ⟨_, w.small, ?_⟩
  rw [← Matrix.mul_assoc P, ← Matrix.mul_assoc P, Matrix.mul_nonsing_inv _ pu,
    Matrix.one_mul, Matrix.mul_assoc _ P⁻¹ P, Matrix.nonsing_inv_mul _ pu, Matrix.mul_one,
    signFactor, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_one, Matrix.mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp w.unit), add_sub_add_right_eq_sub, smul_sub]

private theorem inverse (w : SignWeight H W) (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    (W * signFactor H u * W⁻¹) * (W * signR H u * W⁻¹) = 1 ∧
    (W * signR H u * W⁻¹) * (W * signFactor H u * W⁻¹) = 1 := by
  have wf := (isUnit_iff_isUnit_det _).mp w.unit
  have ok := (isUnit_iff_isUnit_det _).mp (signFactor_isUnit h hu u)
  simp only [← Matrix.mul_assoc, Matrix.mul_assoc _ W⁻¹ W, Matrix.nonsing_inv_mul _ wf,
    Matrix.mul_one, signR, Matrix.mul_assoc W _ (signFactor H u)⁻¹,
    Matrix.mul_assoc W (signFactor H u)⁻¹ (signFactor H u), Matrix.nonsing_inv_mul _ ok,
    Matrix.mul_nonsing_inv _ ok, Matrix.mul_nonsing_inv _ wf, and_self]

theorem right_factor (w : SignWeight H W) (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    ∃ Z : Matrix ι ι ℂ, ‖Z‖ ≤ 2 ∧
      W * signR H u * W⁻¹ * CFC.sqrt (CFC.abs H) =
        signR H u * CFC.sqrt (CFC.abs H) * Z := by
  obtain ⟨J, small, shift⟩ := w.perturbed hu u
  exact exists_resolvent_right_factor
    (Matrix.nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp (signFactor_isUnit h hu u)))
    (w.inverse h hu u).1 shift small (signR_sandwich h hu u)

theorem left_factor (w : SignWeight H W) (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    ∃ Z : Matrix ι ι ℂ, ‖Z‖ ≤ 2 ∧
      CFC.sqrt (CFC.abs H) * (W * signR H u * W⁻¹) =
        Z * (CFC.sqrt (CFC.abs H) * signR H u) := by
  obtain ⟨J, small, shift⟩ := w.perturbed hu u
  exact exists_resolvent_left_factor
    (Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (signFactor_isUnit h hu u)))
    (w.inverse h hu u).2 shift small (signR_sandwich h hu u)

end SignWeight

end
end Lean4QIntegrability.MatrixPath
