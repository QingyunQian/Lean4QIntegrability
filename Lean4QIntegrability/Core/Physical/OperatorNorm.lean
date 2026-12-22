module

public import Lean4QIntegrability.Core.Physical.HilbertSchmidt
public import Mathlib.Analysis.CStarAlgebra.Matrix

/-! # Comparing normalized Hilbert–Schmidt and Euclidean operator norms -/

@[expose] public section

namespace Lean4QIntegrability.Physical

open scoped Matrix.Norms.L2Operator

/-- The physical normalization averages the squared column norms.
The estimate also holds when the physical index set is empty. -/
theorem hsSquared_le_opNorm_sq {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℂ) :
    hsSquared A ≤ ‖A‖ ^ 2 := by
  have column (i : ι) : (∑ j, Complex.normSq (A j i)) ≤ ‖A‖ ^ 2 := by
    have h := A.l2_opNorm_mulVec (EuclideanSpace.single i (1 : ℂ))
    have norm : ‖(EuclideanSpace.equiv ι ℂ).symm (A.col i)‖ ≤ ‖A‖ := by
      simpa [EuclideanSpace.single] using h
    simpa [EuclideanSpace.norm_sq_eq, Complex.normSq_eq_norm_sq, Matrix.col] using
      pow_le_pow_left₀ (norm_nonneg _) norm 2
  rw [hsSquared_eq]
  by_cases empty : Fintype.card ι = 0
  · simp [empty]
  have pos : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Nat.pos_of_ne_zero empty
  apply (div_le_iff₀ pos).mpr
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => column i)).trans ?_
  simp [mul_comm]

end Lean4QIntegrability.Physical
