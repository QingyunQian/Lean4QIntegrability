module

public import Lean4QIntegrability.Core.Matrix.PolarDouble

/-! # The two vector components of a Hermitian dilation -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {ι : Type*}

/-- Left component of the vector in the dilation space. -/
def fstVec (v : EuclideanSpace ℂ (ι ⊕ ι)) : EuclideanSpace ℂ ι :=
  toLp 2 (v.ofLp ∘ Sum.inl)

/-- Right component of the vector in the dilation space. -/
def sndVec (v : EuclideanSpace ℂ (ι ⊕ ι)) : EuclideanSpace ℂ ι :=
  toLp 2 (v.ofLp ∘ Sum.inr)

/-- Assemble two vectors, using the order of the rows in `double`. -/
def pairVec (x y : EuclideanSpace ℂ ι) : EuclideanSpace ℂ (ι ⊕ ι) :=
  toLp 2 (Sum.elim x.ofLp y.ofLp)

@[simp] theorem fstVec_pairVec (x y : EuclideanSpace ℂ ι) : fstVec (pairVec x y) = x := rfl

@[simp] theorem sndVec_pairVec (x y : EuclideanSpace ℂ ι) : sndVec (pairVec x y) = y := rfl

@[simp] theorem pairVec_fstVec_sndVec (v : EuclideanSpace ℂ (ι ⊕ ι)) :
    pairVec (fstVec v) (sndVec v) = v := by
  ext i
  cases i <;> rfl

variable [Fintype ι]

theorem norm_sq_double (v : EuclideanSpace ℂ (ι ⊕ ι)) :
    ‖v‖ ^ 2 = ‖fstVec v‖ ^ 2 + ‖sndVec v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type,
    EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
  rfl

theorem norm_pairVec_sq (x y : EuclideanSpace ℂ ι) :
    ‖pairVec x y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 :=
  norm_sq_double (pairVec x y)

theorem norm_fstVec_le (v : EuclideanSpace ℂ (ι ⊕ ι)) : ‖fstVec v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_double v]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem norm_sndVec_le (v : EuclideanSpace ℂ (ι ⊕ ι)) : ‖sndVec v‖ ≤ ‖v‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq_double v]
  exact le_add_of_nonneg_left (sq_nonneg _)

theorem norm_pairVec_le (x y : EuclideanSpace ℂ ι) : ‖pairVec x y‖ ≤ ‖x‖ + ‖y‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (add_nonneg (norm_nonneg _) (norm_nonneg _))).mp
  rw [norm_sq_double, fstVec_pairVec, sndVec_pairVec]
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

variable [DecidableEq ι]

theorem fstVec_fromBlocks_apply (A B C D : Matrix ι ι ℂ) (v : EuclideanSpace ℂ (ι ⊕ ι)) :
    fstVec (toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℂ) (fromBlocks A B C D) v) =
      toEuclideanCLM (n := ι) (𝕜 := ℂ) A (fstVec v) +
        toEuclideanCLM (n := ι) (𝕜 := ℂ) B (sndVec v) := by
  unfold fstVec
  rw [ofLp_toEuclideanCLM, fromBlocks_mulVec]
  rfl

theorem sndVec_fromBlocks_apply (A B C D : Matrix ι ι ℂ) (v : EuclideanSpace ℂ (ι ⊕ ι)) :
    sndVec (toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℂ) (fromBlocks A B C D) v) =
      toEuclideanCLM (n := ι) (𝕜 := ℂ) C (fstVec v) +
        toEuclideanCLM (n := ι) (𝕜 := ℂ) D (sndVec v) := by
  unfold sndVec
  rw [ofLp_toEuclideanCLM, fromBlocks_mulVec]
  rfl

theorem fstVec_double_apply (T : Matrix ι ι ℂ) (v : EuclideanSpace ℂ (ι ⊕ ι)) :
    fstVec (toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℂ) (double T) v) =
      toEuclideanCLM (n := ι) (𝕜 := ℂ) T (sndVec v) := by
  simp [double, fstVec_fromBlocks_apply]

theorem sndVec_double_apply (T : Matrix ι ι ℂ) (v : EuclideanSpace ℂ (ι ⊕ ι)) :
    sndVec (toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℂ) (double T) v) =
      toEuclideanCLM (n := ι) (𝕜 := ℂ) Tᴴ (fstVec v) := by
  simp [double, sndVec_fromBlocks_apply]

theorem fstVec_apply (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (v : EuclideanSpace ℂ (ι ⊕ ι)) :
    fstVec (toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℂ) M v) =
      toEuclideanCLM (n := ι) (𝕜 := ℂ) M.toBlocks₁₁ (fstVec v) +
        toEuclideanCLM (n := ι) (𝕜 := ℂ) M.toBlocks₁₂ (sndVec v) := by
  simpa only [fromBlocks_toBlocks] using
    fstVec_fromBlocks_apply M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ v

theorem sndVec_apply (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) (v : EuclideanSpace ℂ (ι ⊕ ι)) :
    sndVec (toEuclideanCLM (n := ι ⊕ ι) (𝕜 := ℂ) M v) =
      toEuclideanCLM (n := ι) (𝕜 := ℂ) M.toBlocks₂₁ (fstVec v) +
        toEuclideanCLM (n := ι) (𝕜 := ℂ) M.toBlocks₂₂ (sndVec v) := by
  simpa only [fromBlocks_toBlocks] using
    sndVec_fromBlocks_apply M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ v

end
end Lean4QIntegrability.MatrixPath
