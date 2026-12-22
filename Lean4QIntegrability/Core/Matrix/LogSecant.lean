module

public import Lean4QIntegrability.Core.Matrix.HSAdjoint
public import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Continuity

/-! # An exact two-point formula for the Hermitian logarithm -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix NormedSpace Filter Topology Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder Kronecker

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P Q : Matrix ι ι ℂ}

/-- The logarithmic divided difference with the second argument fixed at one.
At one the value is the derivative, so repeated eigenvalues need no exception. -/
def logSlope : ℝ → ℝ := dslope Real.log 1

theorem logSlope_one : logSlope 1 = 1 := by
  rw [logSlope, dslope_same, Real.deriv_log, inv_one]

theorem continuousOn_logSlope : ContinuousOn logSlope (Ioi 0) :=
  (continuousOn_dslope (Ioi_mem_nhds (show (0 : ℝ) < 1 by norm_num))).mpr
    ⟨Real.continuousOn_log.mono fun _ hx => ne_of_gt hx,
      Real.differentiableAt_log one_ne_zero⟩

theorem logSlope_mul_sub (x : ℝ) : logSlope x * (x - 1) = Real.log x := by
  simpa only [logSlope, smul_eq_mul, mul_comm, Real.log_one, sub_zero] using
    sub_smul_dslope Real.log 1 x

theorem cfc_logSlope_mul_sub (hp : P.PosDef) :
    cfc logSlope P * (P - 1) = CFC.log P := by
  have ha := hp.isHermitian.isSelfAdjoint
  have hf := continuousOn_logSlope.mono (show spectrum ℝ P ⊆ Ioi 0 from
    fun _ hx => hp.isStrictlyPositive.spectrum_pos hx)
  have hid : cfc (fun x : ℝ => x - 1) P = P - 1 := by
    exact (cfc_sub id (1 : ℝ → ℝ) P).trans (by rw [cfc_id ℝ P ha, cfc_one ℝ P ha])
  rw [← hid, ← cfc_mul _ _ _ hf]
  exact cfc_congr fun _ _ => logSlope_mul_sub _

/-- On a pair of positive matrices, the logarithm of the left-right action
is the difference of the two logarithmic multiplication operators. -/
theorem log_kronecker_ratio (hp : P.PosDef) (hq : Q.PosDef) :
    CFC.log (Q⁻¹ᵀ ⊗ₖ P) =
      (1 : Matrix ι ι ℂ) ⊗ₖ CFC.log P - (CFC.log Q)ᵀ ⊗ₖ (1 : Matrix ι ι ℂ) := by
  have h : Commute ((1 : Matrix ι ι ℂ) ⊗ₖ CFC.log P)
      ((CFC.log Q)ᵀ ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    rw [commute_iff_eq, ← mul_kronecker_mul, ← mul_kronecker_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  have herm : IsSelfAdjoint ((1 : Matrix ι ι ℂ) ⊗ₖ CFC.log P -
      (CFC.log Q)ᵀ ⊗ₖ (1 : Matrix ι ι ℂ)) := by
    rw [← isHermitian_iff_isSelfAdjoint, Matrix.IsHermitian, conjTranspose_sub,
      conjTranspose_kronecker, conjTranspose_kronecker, conjTranspose_one,
      (show (CFC.log P).IsHermitian from isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log).eq,
      (show (CFC.log Q).IsHermitian from
        isHermitian_iff_isSelfAdjoint.mpr IsSelfAdjoint.log).transpose.eq]
  conv_rhs => rw [← CFC.log_exp _ herm]
  rw [sub_eq_add_neg, Matrix.exp_add_of_commute _ _ h.neg_right,
    exp_one_kronecker, ← neg_one_smul ℂ, ← smul_kronecker, neg_one_smul,
    exp_kronecker_one, ← transpose_neg, Matrix.exp_transpose, Matrix.exp_neg,
    ← mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, CFC.exp_log P hp.isStrictlyPositive,
    CFC.exp_log Q hq.isStrictlyPositive]

/-- Exact secant identity, with no commutativity assumption on the endpoints. -/
theorem log_sub_eq_logSlope (hp : P.PosDef) (hq : Q.PosDef) :
    (CFC.log P - CFC.log Q).vec =
      cfc logSlope (Q⁻¹ᵀ ⊗ₖ P) *ᵥ ((P - Q) * Q⁻¹).vec := by
  have hi : ((P - Q) * Q⁻¹).vec =
      (Q⁻¹ᵀ ⊗ₖ P - 1) *ᵥ (1 : Matrix ι ι ℂ).vec := by
    rw [sub_mulVec, kronecker_mulVec_vec, transpose_transpose, Matrix.mul_one,
      one_mulVec, Matrix.sub_mul, Matrix.mul_nonsing_inv _ ((isUnit_iff_isUnit_det _).mp hq.isUnit),
      vec_sub]
  rw [hi, mulVec_mulVec, cfc_logSlope_mul_sub (hq.inv.transpose.kronecker hp),
    log_kronecker_ratio hp hq, sub_mulVec, kronecker_mulVec_vec, kronecker_mulVec_vec,
    transpose_one, transpose_transpose, Matrix.mul_one, Matrix.mul_one, Matrix.one_mul,
    Matrix.one_mul, vec_sub]

variable {S : ℝ → Matrix ι ι ℂ}

/-- A mixed left-right action of two positive matrices depends continuously
on its first argument, even through spectral degeneracies. -/
private theorem continuous_logSlope_ratio (hs : Continuous S)
    (hp : ∀ t, (S t).PosDef) (hq : Q.PosDef) :
    Continuous (fun t => cfc logSlope (Q⁻¹ᵀ ⊗ₖ S t)) := by
  have hcont : Continuous (fun t => Q⁻¹ᵀ ⊗ₖ S t) := by
    apply continuous_matrix
    intro i j
    exact continuous_const.mul (hs.matrix_elem i.2 j.2)
  refine hcont.cfc_of_mem_nhdsSet logSlope (isOpen_Ioi.mem_nhdsSet.mpr ?_)
    (fun t => (hq.inv.transpose.kronecker (hp t)).isHermitian.isSelfAdjoint)
    continuousOn_logSlope
  exact iUnion_subset fun t _ hx =>
    (hq.inv.transpose.kronecker (hp t)).isStrictlyPositive.spectrum_pos hx

/-- The time derivative of the logarithm at a positive definite matrix.
The input is the right logarithmic derivative of the path. -/
def logVelocity (P X : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => (cfc logSlope (hsAd P) *ᵥ X.vec) (j, i)

theorem vec_logVelocity (P X : Matrix ι ι ℂ) :
    (logVelocity P X).vec = cfc logSlope (hsAd P) *ᵥ X.vec := rfl

/-- No choice of a differentiable eigenbasis is needed. The two-point formula
gives the derivative by holding the second endpoint fixed. -/
theorem hasDerivAt_log (hs : Continuous S) (hp : ∀ t, (S t).PosDef)
    {t : ℝ} {X : Matrix ι ι ℂ} (d : HasDerivAt S X t) :
    HasDerivAt (fun u => CFC.log (S u)) (logVelocity (S t) (X * (S t)⁻¹)) t := by
  let F (p : ℝ × Matrix ι ι ℂ) :=
    cfc logSlope ((S t)⁻¹ᵀ ⊗ₖ S p.1) *ᵥ (p.2 * (S t)⁻¹).vec
  have hc : Continuous F := by
    apply ((continuous_logSlope_ratio hs hp (hp t)).comp continuous_fst).matrix_mulVec
    exact continuous_pi fun i => (continuous_snd.mul continuous_const).matrix_elem i.2 i.1
  let G (p : ℝ × Matrix ι ι ℂ) := Matrix.of fun i j => F p (j, i)
  have hg : Continuous G := continuous_matrix fun i j => (continuous_apply (j, i)).comp hc
  rw [hasDerivAt_iff_tendsto_slope] at d ⊢
  have hy : Tendsto id (𝓝[≠] t) (𝓝 t) := tendsto_id.mono_left nhdsWithin_le_nhds
  apply (hg.continuousAt.tendsto.comp (hy.prodMk_nhds d)).congr'
  refine Eventually.of_forall fun y => ?_
  apply vec_inj.mp
  change cfc logSlope ((S t)⁻¹ᵀ ⊗ₖ S y) *ᵥ (slope S t y * (S t)⁻¹).vec = _
  rw [slope_def_module, slope_def_module, Matrix.smul_mul, vec_smul, vec_smul,
    mulVec_smul, log_sub_eq_logSlope (hp y) (hp t)]

end
end Lean4QIntegrability.MatrixPath
