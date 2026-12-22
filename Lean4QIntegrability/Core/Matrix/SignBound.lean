module

public import Lean4QIntegrability.Core.Matrix.SignResolvent
import Lean4QIntegrability.Core.Matrix.BalancedNorm
import Mathlib.Tactic.Linarith

/-! # A dimension-free contraction for the compact sign resolvent -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ}

theorem signR_commute_of (h : H.IsHermitian) (hu : IsUnit H)
    {X : Matrix ι ι ℂ} (hx : Commute X H) (u : ℝ) : Commute X (signR H u) := by
  have ok := signFactor_isUnit h hu u
  rw [signR, Matrix.nonsing_inv_eq_ringInverse, Ring.inverse_of_isUnit ok]
  apply Commute.units_inv_right
  exact (hx.smul_right _).add_right ((Commute.one_right X).smul_right _)

theorem signR_commute_abs (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    Commute (CFC.abs H) (signR H u) :=
  signR_commute_of h hu (CFC.commute_abs_self H h.isSelfAdjoint.isStarNormal) u

private theorem cayley_unitary (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    star (signFactor H u) * signR H u ∈ unitaryGroup ι ℂ := by
  have one : signFactor H u * signR H u = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (signFactor_isUnit h hu u))
  rw [mem_unitaryGroup_iff', star_mul, star_star, ← Matrix.mul_assoc,
    Matrix.mul_assoc (star (signR H u)), signFactor_mul_star h, ← star_mul_signFactor h,
    ← Matrix.mul_assoc, ← star_mul, one, star_one, Matrix.one_mul, one]

/-- The normalized real part of the inverse has norm at most one.
This follows by averaging the identity and a unitary Cayley transform. -/
theorem signR_contraction (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    ‖(1 - u) • (H * signR H u)‖ ≤ 1 := by
  rcases subsingleton_or_nontrivial (Matrix ι ι ℂ) with sub | nontriv
  · rw [Subsingleton.elim ((1 - u) • (H * signR H u)) 0, norm_zero]
    norm_num
  have one : signFactor H u * signR H u = 1 :=
    Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp (signFactor_isUnit h hu u))
  have avg : (2 : ℝ) • ((1 - u) • (H * signR H u)) =
      star (signFactor H u) * signR H u + 1 := by
    rw [← one, ← Matrix.add_mul, star_signFactor h, signFactor, sub_add_add_cancel,
      ← two_smul ℝ, Matrix.smul_mul, Matrix.smul_mul]
  have le := norm_add_le (star (signFactor H u) * signR H u) 1
  rw [← avg, norm_smul, CStarRing.norm_of_mem_unitary (cayley_unitary h hu u),
    CStarRing.norm_one, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at le
  linarith

theorem signR_sandwich (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    ‖(1 - u) • (CFC.sqrt (CFC.abs H) * signR H u * CFC.sqrt (CFC.abs H))‖ ≤ 1 := by
  let Z := (1 - u) • signR H u
  have eq : ‖CFC.abs H * Z‖ = ‖H * Z‖ := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), sq, sq,
      ← CStarRing.norm_star_mul_self, ← CStarRing.norm_star_mul_self, star_mul,
      (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg H)).star_eq, ← Matrix.mul_assoc,
      Matrix.mul_assoc (star Z), CFC.abs_mul_abs, star_mul]
    simp only [Matrix.mul_assoc]
  have left : ‖CFC.abs H * Z‖ ≤ 1 := by
    rw [eq, show H * Z = (1 - u) • (H * signR H u) from Matrix.mul_smul _ _ _]
    exact signR_contraction h hu u
  have right : ‖Z * CFC.abs H‖ ≤ 1 := by
    rw [← ((signR_commute_abs h hu u).smul_right (1 - u)).eq]
    exact left
  have root := (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (CFC.abs H)))
  have bound := norm_sq_sandwich_le root root Z
  rw [sq (CFC.sqrt _), CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg H)] at bound
  have le := bound.trans (mul_le_mul left right (norm_nonneg _) zero_le_one)
  simp only [Z, Matrix.mul_smul, Matrix.smul_mul] at le
  nlinarith

theorem abs_posDef (hu : IsUnit H) : (CFC.abs H).PosDef :=
  Matrix.isStrictlyPositive_iff_posDef.mp
    (IsStrictlyPositive.sqrt _ (CStarAlgebra.isStrictlyPositive_iff_eq_star_mul_self.mpr
      ⟨H, hu, rfl⟩))

/-- The same bound for the reflected imaginary axis. -/
theorem star_signR_sandwich (h : H.IsHermitian) (hu : IsUnit H) (u : ℝ) :
    ‖(1 - u) • (CFC.sqrt (CFC.abs H) * star (signR H u) * CFC.sqrt (CFC.abs H))‖ ≤ 1 := by
  rw [← norm_star, star_smul, star_trivial, star_mul, star_mul,
    (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (CFC.abs H))).star_eq, star_star, ← Matrix.mul_assoc]
  exact signR_sandwich h hu u

theorem integral_signR_right_sqrt (h : H.IsHermitian) (hu : IsUnit H) :
    (∫ u in Icc (0 : ℝ) 1, signR H u * CFC.sqrt (CFC.abs H) *
      star (signR H u * CFC.sqrt (CFC.abs H))) = (Real.pi / 2) • (1 : Matrix ι ι ℂ) := by
  rw [← integral_abs_signDenom_inv h hu]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  simp only [star_mul, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (CFC.abs H))).star_eq]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (signR H u),
    CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg H), ← (signR_commute_abs h hu u).eq,
    Matrix.mul_assoc, signR_mul_star h]

theorem integral_signR_left_sqrt (h : H.IsHermitian) (hu : IsUnit H) :
    (∫ u in Icc (0 : ℝ) 1, star (CFC.sqrt (CFC.abs H) * signR H u) *
      (CFC.sqrt (CFC.abs H) * signR H u)) = (Real.pi / 2) • (1 : Matrix ι ι ℂ) := by
  rw [← integral_abs_signDenom_inv h hu]
  apply setIntegral_congr_fun measurableSet_Icc
  intro u _
  have commute := congrArg star (signR_commute_abs h hu u).eq
  simp only [star_mul, (IsSelfAdjoint.of_nonneg (CFC.abs_nonneg H)).star_eq] at commute
  simp only [star_mul, (IsSelfAdjoint.of_nonneg (CFC.sqrt_nonneg (CFC.abs H))).star_eq]
  rw [← Matrix.mul_assoc, Matrix.mul_assoc (star (signR H u)),
    CFC.sqrt_mul_sqrt_self _ (CFC.abs_nonneg H), commute, Matrix.mul_assoc, star_mul_signR h]

end
end Lean4QIntegrability.MatrixPath
