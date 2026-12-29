module

public import Lean4QIntegrability.Models.AlternatingPXP.Polar
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.ExpLog.Basic
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential

/-! Adapted for this model from Yupeng Wang's archived matrix development at
795e9a42bcca5735cbd668b388fd53034b89e7e6, Lean4QIntegrability/Core/Matrix/TransportedLog.lean. -/

@[expose] public section

namespace Lean4QIntegrability.AlternatingPXP.MatrixPath

open Matrix NormedSpace Set
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder ContDiff
noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (A B : Matrix ι ι ℂ)

/-- Two successive half steps. Multiplication order matters. -/
def splitProduct (x : ℝ) : Matrix ι ι ℂ :=
  exp ((x / 2) • A) * exp ((x / 2) • B)

theorem splitProduct_isUnit (x : ℝ) : IsUnit (splitProduct A B x) :=
  (Matrix.isUnit_exp _).mul (Matrix.isUnit_exp _)

theorem contDiff_splitProduct : ContDiff ℝ ∞ (splitProduct A B) := by
  have h : ContDiff ℝ ∞ (exp : Matrix ι ι ℂ → Matrix ι ι ℂ) :=
    contDiff_iff_contDiffAt.mpr fun x => (exp_analytic x).contDiffAt
  unfold splitProduct
  exact (h.comp (show ContDiff ℝ ∞ (fun x : ℝ => (x / 2) • A) by fun_prop)).mul
    (h.comp (show ContDiff ℝ ∞ (fun x : ℝ => (x / 2) • B) by fun_prop))

/-- Positive definite product whose logarithm is transported. -/
def splitPositive (x : ℝ) : Matrix ι ι ℂ :=
  splitProduct A B x * star (splitProduct A B x)

theorem splitPositive_posDef (x : ℝ) : (splitPositive A B x).PosDef :=
  posDef_mul_star (splitProduct_isUnit A B x)

def splitUnitary (x : ℝ) : Matrix ι ι ℂ := polar (splitProduct A B x)

theorem splitUnitary_mem (x : ℝ) : splitUnitary A B x ∈ unitaryGroup ι ℂ :=
  polar_unitary (splitProduct_isUnit A B x)

theorem contDiff_splitUnitary : ContDiff ℝ ∞ (splitUnitary A B) :=
  contDiff_polar (contDiff_splitProduct A B) (splitProduct_isUnit A B)

/-- End value at t of the unitary transport starting from the identity at zero. -/
def splitTransport (t : ℝ) (ht : 0 ≤ t) : Matrix ι ι ℂ :=
  transport (splitUnitary A B) (contDiff_splitUnitary A B) (splitUnitary_mem A B) ht t

theorem splitTransport_mem (t : ℝ) (ht : 0 ≤ t) : splitTransport A B t ht ∈ unitaryGroup ι ℂ :=
  transport_unitary (contDiff_splitUnitary A B) (splitUnitary_mem A B) ht t ⟨ht, le_rfl⟩

/-- Scale the transported self-adjoint logarithm by the reciprocal of the step.
The zero endpoint can be used for transport. Applications use a positive step. -/
def transportedLog (t : ℝ) (ht : 0 ≤ t) : Matrix ι ι ℂ :=
  let V := splitTransport A B t ht
  t⁻¹ • (star V * CFC.log (splitPositive A B t) * V)

theorem transportedLog_hermitian (t : ℝ) (ht : 0 ≤ t) : (transportedLog A B t ht).IsHermitian := by
  unfold transportedLog
  apply IsHermitian.smul _ (IsSelfAdjoint.all _)
  apply isHermitian_iff_isSelfAdjoint.mpr
  have h : IsSelfAdjoint (CFC.log (splitPositive A B t)) := IsSelfAdjoint.log
  unfold IsSelfAdjoint
  rw [star_mul, star_mul, star_star, h, mul_assoc]

end
end Lean4QIntegrability.AlternatingPXP.MatrixPath
