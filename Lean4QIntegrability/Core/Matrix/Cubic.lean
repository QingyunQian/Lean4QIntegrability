module

public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Tactic.Module

namespace Lean4QIntegrability.MatrixPath

open NormedSpace
open scoped Matrix.Norms.Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}

private theorem exp_component {P B : Matrix ι ι ℂ} {y : ℝ} (h : P * B = y • P) :
    P * exp B = Real.exp y • P := by
  have e : SemiconjBy P B (algebraMap ℝ (Matrix ι ι ℂ) y) := by
    rw [SemiconjBy, h, Algebra.smul_def]
  rw [Real.exp_eq_exp_ℝ, Algebra.smul_def, algebraMap_exp_comm]
  exact e.exp_right

/-- If `A³ = A`, its exponential is quadratic in `A`. The components
`1 - A²` and `(A² ± A) / 2` see eigenvalues zero and ±1 respectively.
No self-adjointness or sign condition on time is needed. -/
public theorem exp_smul_of_cubic (hA : A ^ 3 = A) (x : ℝ) :
    exp (x • A) = 1 + Real.sinh x • A + (Real.cosh x - 1) • (A * A) := by
  have cube : A * A * A = A := by simpa only [pow_succ, pow_zero, one_mul] using hA
  have zero : (1 - A * A) * exp (x • A) = Real.exp 0 • (1 - A * A) := by
    apply exp_component
    rw [mul_smul_comm, sub_mul, one_mul, cube, sub_self, smul_zero, zero_smul]
  have pos : (A * A + A) * exp (x • A) = Real.exp x • (A * A + A) := by
    apply exp_component
    rw [mul_smul_comm, add_mul, cube, add_comm]
  have neg : (A * A - A) * exp (x • A) = Real.exp (-x) • (A * A - A) := by
    apply exp_component
    rw [mul_smul_comm, sub_mul, cube, neg_smul, ← smul_neg, neg_sub]
  calc
    _ = (1 - A * A) * exp (x • A) +
        (1 / 2 : ℝ) • ((A * A + A) * exp (x • A)) +
        (1 / 2 : ℝ) • ((A * A - A) * exp (x • A)) := by
      rw [sub_mul, one_mul, add_mul, sub_mul]
      module
    _ = _ := by
      rw [zero, pos, neg, Real.exp_zero, Real.sinh_eq, Real.cosh_eq]
      module

end Lean4QIntegrability.MatrixPath
