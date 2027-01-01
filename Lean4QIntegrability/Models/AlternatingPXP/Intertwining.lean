module

public import Lean4QIntegrability.Models.AlternatingPXP.Polar
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic

/-! Adapted for this model from Yupeng Wang's archived matrix development at
795e9a42bcca5735cbd668b388fd53034b89e7e6, Lean4QIntegrability/Core/Matrix/Intertwining.lean. -/

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP.MatrixPath

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff

variable {ι κ : Type*} [Fintype ι] [Fintype κ]
  {A : Matrix ι ι ℂ} {B : Matrix κ κ ℂ} {J : Matrix ι κ ℂ}

section
variable [DecidableEq ι] [DecidableEq κ]

private theorem conjugate_iff (U : unitaryGroup ι ℂ) (V : unitaryGroup κ ℂ) :
    (U.val * A * star U.val) * J = J * (V.val * B * star V.val) ↔
      A * (star U.val * J * V.val) = (star U.val * J * V.val) * B := by
  have hu := mem_unitaryGroup_iff.mp U.property
  have hu' := mem_unitaryGroup_iff'.mp U.property
  have hv := mem_unitaryGroup_iff.mp V.property
  have hv' := mem_unitaryGroup_iff'.mp V.property
  constructor
  · intro h
    calc
      _ = star U.val * ((U.val * A * star U.val) * J) * V.val := by
        simp only [← Matrix.mul_assoc, hu', Matrix.one_mul]
      _ = _ := by rw [h]; simp only [Matrix.mul_assoc, hv', Matrix.mul_one]
  · intro h
    calc
      _ = U.val * (A * (star U.val * J * V.val)) * star V.val := by
        simp only [Matrix.mul_assoc, hv, Matrix.mul_one]
      _ = _ := by rw [h]; simp only [← Matrix.mul_assoc, hu, Matrix.one_mul]

private theorem diagonal_intertwines {x : ι → ℝ} {y : κ → ℝ}
    (h : diagonal (RCLike.ofReal ∘ x) * J = J * diagonal (RCLike.ofReal ∘ y)) (f : ℝ → ℝ) :
    diagonal (RCLike.ofReal ∘ f ∘ x) * J = J * diagonal (RCLike.ofReal ∘ f ∘ y) := by
  ext i j
  have he := congrArg (fun M : Matrix ι κ ℂ => M i j) h
  simp only [diagonal_mul, mul_diagonal, Function.comp_apply] at he ⊢
  by_cases hz : J i j = 0
  · simp [hz]
  rw [mul_comm (J i j)] at he
  have heq : x i = y j := RCLike.ofReal_injective (mul_right_cancel₀ hz he)
  rw [heq, mul_comm]

/-- A rectangular map intertwining Hermitian matrices also intertwines their real
functional calculi. No choice of eigenvectors has to agree across dimensions. -/
theorem intertwine_cfc (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : A * J = J * B) (f : ℝ → ℝ) : cfc f A * J = J * cfc f B := by
  have h' := h
  rw [ha.spectral_theorem, hb.spectral_theorem, Unitary.conjStarAlgAut_apply,
    Unitary.conjStarAlgAut_apply] at h'
  rw [ha.cfc_eq, hb.cfc_eq, IsHermitian.cfc, IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Unitary.conjStarAlgAut_apply]
  exact (conjugate_iff ha.eigenvectorUnitary hb.eigenvectorUnitary).mpr
    (diagonal_intertwines ((conjugate_iff ha.eigenvectorUnitary hb.eigenvectorUnitary).mp h') f)

theorem intertwine_exp (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : A * J = J * B) : exp A * J = J * exp B := by
  rw [← CFC.real_exp_eq_normedSpace_exp ha.isSelfAdjoint,
    ← CFC.real_exp_eq_normedSpace_exp hb.isSelfAdjoint]
  exact intertwine_cfc ha hb h _

theorem intertwine_log (ha : A.IsHermitian) (hb : B.IsHermitian)
    (h : A * J = J * B) : CFC.log A * J = J * CFC.log B :=
  intertwine_cfc ha hb h Real.log

end

open scoped Classical in
theorem intertwine_sqrt (ha : A.PosSemidef) (hb : B.PosSemidef)
    (h : A * J = J * B) : CFC.sqrt A * J = J * CFC.sqrt B := by
  rw [CFC.sqrt_eq_cfc, CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ A, cfc_nnreal_eq_real _ B]
  exact intertwine_cfc ha.1 hb.1 h _

variable [DecidableEq ι] [DecidableEq κ]

theorem intertwine_inv (ha : IsUnit A) (hb : IsUnit B) (h : A * J = J * B) :
    A⁻¹ * J = J * B⁻¹ := by
  calc
    _ = A⁻¹ * (J * B) * B⁻¹ := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hb),
        Matrix.mul_one]
    _ = _ := by
      rw [← h, ← Matrix.mul_assoc, nonsing_inv_mul _ ((isUnit_iff_isUnit_det _).mp ha),
        Matrix.one_mul]

theorem intertwine_polar (ha : IsUnit A) (hb : IsUnit B) (h : A * J = J * B)
    (hs : star A * J = J * star B) : polar A * J = J * polar B := by
  have hp := posDef_mul_star ha
  have hq := posDef_mul_star hb
  have hx : A * star A * J = J * (B * star B) := by
    rw [Matrix.mul_assoc, hs, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have hr := intertwine_inv (IsStrictlyPositive.sqrt _ hp.isStrictlyPositive).isUnit
    (IsStrictlyPositive.sqrt _ hq.isStrictlyPositive).isUnit
    (intertwine_sqrt hp.posSemidef hq.posSemidef hx)
  unfold polar
  rw [Matrix.mul_assoc, h, ← Matrix.mul_assoc, hr, Matrix.mul_assoc]

end Lean4QIntegrability.AlternatingPXP.MatrixPath
