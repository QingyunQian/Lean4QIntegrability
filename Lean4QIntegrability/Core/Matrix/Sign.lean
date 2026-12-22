module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Abs

/-! # Sign of an invertible Hermitian matrix -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath

open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

/-- The matrix sign, used on invertible Hermitian matrices. -/
noncomputable def matrixSign {ι : Type*} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) :
    Matrix ι ι ℂ :=
  (CFC.abs H)⁻¹ * H

end Lean4QIntegrability.MatrixPath
