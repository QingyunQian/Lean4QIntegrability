module

public import Lean4QIntegrability.Core.Matrix.TransportedLog
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! # The derivative of a split exponential product -/

namespace Lean4QIntegrability.MatrixPath

open Matrix NormedSpace
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Differentiate the two half steps, placing the first generator on
the left and the second on the right. Neither generator needs to be
Hermitian or to commute with the other. -/
public theorem hasDerivAt_splitProduct (A B : Matrix ι ι ℂ) (t : ℝ) :
    HasDerivAt (splitProduct A B)
      ((1 / 2 : ℝ) • (A * splitProduct A B t + splitProduct A B t * B)) t := by
  have left := hasDerivAt_exp_smul_const' ((1 / 2 : ℝ) • A) t
  have right := hasDerivAt_exp_smul_const ((1 / 2 : ℝ) • B) t
  simpa only [splitProduct, smul_smul, mul_one_div, Matrix.smul_mul, Matrix.mul_smul,
    smul_add, Matrix.mul_assoc] using! left.mul right

end Lean4QIntegrability.MatrixPath
