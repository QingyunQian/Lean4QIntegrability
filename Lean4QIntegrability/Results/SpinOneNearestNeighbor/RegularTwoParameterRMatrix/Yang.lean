module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.BLBQ
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Difference
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.Module

/-! # Embedding rules for two-site spin-one bonds and the permutation solution -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open ReshetikhinCondition (swapDensity leftBond rightBond)
open BLBQ
open scoped Matrix Matrix.Norms.Operator

noncomputable section

theorem left_add (A B : Bond) : leftBond (A + B) = leftBond A + leftBond B :=
  Op.embed_add _ _ _

theorem right_add (A B : Bond) : rightBond (A + B) = rightBond A + rightBond B :=
  Op.embed_add _ _ _

theorem left_scale (c : ℂ) (A : Bond) : leftBond (c • A) = c • leftBond A :=
  Op.embed_smul _ _ _

theorem right_scale (c : ℂ) (A : Bond) : rightBond (c • A) = c • rightBond A :=
  Op.embed_smul _ _ _

theorem left_one : leftBond (1 : Bond) = 1 := Op.embed_one _

theorem right_one : rightBond (1 : Bond) = 1 := Op.embed_one _

def yang (z : ℂ) : Bond := 1 + z • swapDensity 3

theorem yang_solution : Solution yang (swapDensity 3) where
  analytic _ := analyticAt_const.add (analyticAt_id.smul analyticAt_const)
  regular := by simp [yang]
  braid x y := by
    simp only [yang, left_add, right_add, left_scale, right_scale, left_one, right_one]
    apply columns
    intro i j k
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_smul, leftP, rightP]
    module
  tangent := by
    convert ((hasDerivAt_id' (0 : ℂ)).smul_const (swapDensity 3)).const_add (1 : Bond) using 1
      <;> first | rfl | simp

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
