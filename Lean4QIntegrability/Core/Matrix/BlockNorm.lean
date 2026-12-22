module

public import Lean4QIntegrability.Core.Matrix.PolarDouble

/-! # Operator norm bounds for the blocks in a Hermitian dilation -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath

open Matrix WithLp
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {r : ℝ}

private noncomputable def energy (x : ι → ℂ) : ℝ := ∑ i, ‖x i‖ ^ 2

private theorem norm_le_iff (A : Matrix ι ι ℂ) (hr : 0 ≤ r) :
    ‖A‖ ≤ r ↔ ∀ x : ι → ℂ, energy (A *ᵥ x) ≤ r ^ 2 * energy x := by
  rw [← l2_opNorm_toEuclideanCLM]
  constructor
  · intro h x
    have b := (toEuclideanCLM (n := ι) (𝕜 := ℂ) A).le_of_opNorm_le h (toLp 2 x)
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, ofLp_toLp, energy]
      using pow_le_pow_left₀ (norm_nonneg _) b 2
  · intro h
    refine (toEuclideanCLM (n := ι) (𝕜 := ℂ) A).opNorm_le_bound hr fun x => ?_
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hr (norm_nonneg x))).mp
    simpa only [mul_pow, EuclideanSpace.norm_sq_eq, ofLp_toEuclideanCLM, energy] using h x.ofLp

omit [DecidableEq ι] in
private theorem energy_sum (x y : ι → ℂ) : energy (Sum.elim x y) = energy x + energy y := by
  simp [energy, Fintype.sum_sum_type]

private theorem block_bound (A B C D : Matrix ι ι ℂ) (hr : 0 ≤ r) :
    ‖fromBlocks A B C D‖ ≤ r ↔ ∀ x y : ι → ℂ,
      energy (A *ᵥ x + B *ᵥ y) + energy (C *ᵥ x + D *ᵥ y) ≤ r ^ 2 * (energy x + energy y) := by
  rw [norm_le_iff _ hr]
  constructor
  · intro h x y
    simpa only [fromBlocks_mulVec, energy_sum, Sum.elim_comp_inl, Sum.elim_comp_inr]
      using h (Sum.elim x y)
  · intro h v
    rw [fromBlocks_mulVec, energy_sum]
    have e : energy v = energy (v ∘ Sum.inl) + energy (v ∘ Sum.inr) := by
      simpa only [Sum.elim_comp_inl_inr] using energy_sum (v ∘ Sum.inl) (v ∘ Sum.inr)
    rw [e]
    exact h _ _

omit [DecidableEq ι] in
private theorem energy_zero : energy (0 : ι → ℂ) = 0 := by simp [energy]

/-- Compression to the upper right block is contractive. -/
theorem norm_toBlocks₁₂_le (M : Matrix (ι ⊕ ι) (ι ⊕ ι) ℂ) : ‖M.toBlocks₁₂‖ ≤ ‖M‖ := by
  let A := M.toBlocks₁₁
  let B := M.toBlocks₁₂
  let C := M.toBlocks₂₁
  let D := M.toBlocks₂₂
  have le : ‖fromBlocks A B C D‖ ≤ ‖M‖ := (congrArg norm (fromBlocks_toBlocks M)).le
  apply (norm_le_iff _ (norm_nonneg M)).mpr
  intro x
  have h := (block_bound _ _ _ _ (norm_nonneg M)).mp le 0 x
  simp only [mulVec_zero, zero_add, energy_zero] at h
  exact le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => sq_nonneg _)) h

/-- On an orthogonal direct sum, the larger of the two norms determines the norm. -/
theorem norm_blockDiag (D E : Matrix ι ι ℂ) :
    ‖fromBlocks D 0 0 E‖ = max ‖D‖ ‖E‖ := by
  have eq (r : ℝ) (hr : 0 ≤ r) :
      ‖fromBlocks D 0 0 E‖ ≤ r ↔ max ‖D‖ ‖E‖ ≤ r := by
    rw [block_bound _ _ _ _ hr, max_le_iff, norm_le_iff _ hr, norm_le_iff _ hr]
    simp only [zero_mulVec, add_zero, zero_add, mul_add]
    constructor
    · intro h
      exact ⟨fun x => by simpa only [mulVec_zero, energy_zero, mul_zero, add_zero] using h x 0,
        fun x => by simpa only [mulVec_zero, energy_zero, mul_zero, zero_add] using h 0 x⟩
    · exact fun h x y => add_le_add (h.1 x) (h.2 y)
  exact le_antisymm ((eq _ (le_max_of_le_left (norm_nonneg D))).mpr le_rfl)
    ((eq _ (norm_nonneg _)).mp le_rfl)

/-- Hermitian dilation preserves the operator norm. -/
theorem norm_double (D : Matrix ι ι ℂ) : ‖double D‖ = ‖D‖ := by
  refine le_antisymm ?_ (norm_toBlocks₁₂_le (double D))
  rw [double, block_bound _ _ _ _ (norm_nonneg D)]
  intro x y
  have d := (norm_le_iff D (norm_nonneg D)).mp le_rfl y
  have e := (norm_le_iff Dᴴ (norm_nonneg D)).mp (l2_opNorm_conjTranspose D).le x
  rw [zero_mulVec, zero_mulVec, zero_add, add_zero, add_comm (energy x), mul_add]
  exact add_le_add d e

omit [DecidableEq ι] in
theorem blockDiag_mul_double (D E X : Matrix ι ι ℂ) :
    fromBlocks D 0 0 E * double X = fromBlocks 0 (D * X) (E * Xᴴ) 0 := by
  simp only [double, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

omit [DecidableEq ι] in
theorem double_mul_blockDiag (X D E : Matrix ι ι ℂ) :
    double X * fromBlocks D 0 0 E = fromBlocks 0 (X * E) (Xᴴ * D) 0 := by
  simp only [double, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add]

omit [DecidableEq ι] in
theorem blockDiag_mul_double_mul_star (D E X : Matrix ι ι ℂ) :
    fromBlocks D 0 0 E * double X * star (fromBlocks D 0 0 E) = double (D * X * star E) := by
  simp only [double, star_eq_conjTranspose, fromBlocks_conjTranspose,
    conjTranspose_zero, fromBlocks_multiply, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.mul_assoc]

end Lean4QIntegrability.MatrixPath
