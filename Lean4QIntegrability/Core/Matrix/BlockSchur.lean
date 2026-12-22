module

public import Lean4QIntegrability.Core.Matrix.BlockBand
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-! # Schur bounds for compressed matrix blocks

Bounds for the sums of block norms in each row and column give an
operator norm estimate without a factor depending on the dimension
of the blocks or their number. -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open scoped Matrix.Norms.L2Operator
open Matrix

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {P : Fin n → Matrix ι ι ℂ} {A : Matrix ι ι ℂ}

private theorem op_mul_apply (A B : Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    toEuclideanCLM (𝕜 := ℂ) (A * B) x =
      toEuclideanCLM (𝕜 := ℂ) A (toEuclideanCLM (𝕜 := ℂ) B x) := by rw [map_mul]; rfl

private theorem op_sum_apply (F : Fin n → Matrix ι ι ℂ) (x : EuclideanSpace ℂ ι) :
    toEuclideanCLM (𝕜 := ℂ) (∑ i, F i) x = ∑ i, toEuclideanCLM (𝕜 := ℂ) (F i) x := by
  rw [map_sum, _root_.sum_apply]

theorem BlockResolution.sum_norm_sq (hP : BlockResolution P) (x : EuclideanSpace ℂ ι) :
    ∑ i, ‖toEuclideanCLM (𝕜 := ℂ) (P i) x‖ ^ 2 = ‖x‖ ^ 2 := by
  have proj (i : Fin n) :
      inner ℂ (toEuclideanCLM (𝕜 := ℂ) (P i) x)
          (toEuclideanCLM (𝕜 := ℂ) (P i) x) =
        inner ℂ x (toEuclideanCLM (𝕜 := ℂ) (P i) x) := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    change inner ℂ x (star (toEuclideanCLM (𝕜 := ℂ) (P i)) (toEuclideanCLM (𝕜 := ℂ) (P i) x)) = _
    rw [← map_star, Matrix.star_eq_conjTranspose, (hP.hermitian i).eq, ← op_mul_apply,
      hP.mul_self]
  calc
    _ = ∑ i, (inner ℂ x (toEuclideanCLM (𝕜 := ℂ) (P i) x)).re := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← proj]
      exact (inner_self_eq_norm_sq (𝕜 := ℂ) _).symm
    _ = _ := by
      rw [← Complex.re_sum, ← inner_sum, ← op_sum_apply, hP.sum, map_one]
      exact inner_self_eq_norm_sq (𝕜 := ℂ) _

private theorem row_action (hP : BlockResolution P) (A : Matrix ι ι ℂ)
    (i : Fin n) (x : EuclideanSpace ℂ ι) :
    ‖toEuclideanCLM (𝕜 := ℂ) (P i) (toEuclideanCLM (𝕜 := ℂ) A x)‖ ≤
      ∑ j, ‖P i * A * P j‖ * ‖toEuclideanCLM (𝕜 := ℂ) (P j) x‖ := by
  have decompose : P i * A = ∑ j, (P i * A * P j) * P j := by
    simp only [mul_assoc, hP.mul_self, ← Finset.mul_sum, hP.sum, mul_one]
  conv_lhs => rw [← op_mul_apply, decompose, op_sum_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [op_mul_apply, ← Matrix.l2_opNorm_toEuclideanCLM (P i * A * P j)]
  exact ContinuousLinearMap.le_opNorm _ _

private theorem row_square {R : ℝ} (hP : BlockResolution P) (A : Matrix ι ι ℂ)
    (i : Fin n) (x : EuclideanSpace ℂ ι) (row : ∑ j, ‖P i * A * P j‖ ≤ R) :
    ‖toEuclideanCLM (𝕜 := ℂ) (P i) (toEuclideanCLM (𝕜 := ℂ) A x)‖ ^ 2 ≤
      R * ∑ j, ‖P i * A * P j‖ * ‖toEuclideanCLM (𝕜 := ℂ) (P j) x‖ ^ 2 := by
  apply (pow_le_pow_left₀ (norm_nonneg _) (row_action hP A i x) 2).trans
  apply le_trans _ (mul_le_mul_of_nonneg_right row (Finset.sum_nonneg fun _ _ =>
    mul_nonneg (norm_nonneg _) (sq_nonneg _)))
  apply Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => norm_nonneg _
  · exact fun _ _ => mul_nonneg (norm_nonneg _) (sq_nonneg _)
  · intro j _
    exact le_of_eq (by ring)

/-- Schur's bound for an arbitrary orthogonal block decomposition. -/
theorem BlockResolution.norm_le_of_row_col {R C : ℝ} (hP : BlockResolution P)
    (hr : 0 ≤ R) (hc : 0 ≤ C)
    (rows : ∀ i, ∑ j, ‖P i * A * P j‖ ≤ R)
    (cols : ∀ j, ∑ i, ‖P i * A * P j‖ ≤ C) :
    ‖A‖ ≤ Real.sqrt (R * C) := by
  rw [← Matrix.l2_opNorm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun x => ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, Real.sq_sqrt (mul_nonneg hr hc),
    ← hP.sum_norm_sq (toEuclideanCLM (𝕜 := ℂ) A x), ← hP.sum_norm_sq x]
  apply (Finset.sum_le_sum (s := Finset.univ) fun i _ => row_square hP A i x (rows i)).trans
  rw [← Finset.mul_sum, Finset.sum_comm, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hr
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (cols j) (sq_nonneg _)

/-- A common row and column sum bound is already a bound on the norm. -/
theorem BlockResolution.norm_le_of_sums {K : ℝ} (hP : BlockResolution P)
    (pos : 0 ≤ K) (rows : ∀ i, ∑ j, ‖P i * A * P j‖ ≤ K)
    (cols : ∀ j, ∑ i, ‖P i * A * P j‖ ≤ K) : ‖A‖ ≤ K := by
  exact (hP.norm_le_of_row_col pos pos rows cols).trans_eq (Real.sqrt_mul_self pos)

private theorem card_near_le (i : Fin n) (b : ℕ) :
    (Finset.univ.filter fun j : Fin n => Nat.dist i.val j.val ≤ b).card ≤ 2 * b + 1 := by
  rw [← Finset.card_range (2 * b + 1)]
  refine Finset.card_le_card_of_injOn (fun j : Fin n => j.val + b - i.val) ?_ ?_
  · intro j hj
    have h := (Finset.mem_filter.mp hj).2
    apply Finset.mem_range.mpr
    dsimp only
    unfold Nat.dist at h
    omega
  · intro j hj k hk eq
    have h := (Finset.mem_filter.mp hj).2
    have g := (Finset.mem_filter.mp hk).2
    unfold Nat.dist at h g
    dsimp only at eq
    apply Fin.ext
    omega

private theorem sum_near_le {K : ℝ} {b : ℕ} {f : Fin n → ℝ}
    (i : Fin n) (hk : 0 ≤ K) (bound : ∀ j, f j ≤ K)
    (far : ∀ j, b < Nat.dist i.val j.val → f j = 0) :
    ∑ j, f j ≤ (2 * (b : ℝ) + 1) * K := by
  let s := Finset.univ.filter fun j : Fin n => Nat.dist i.val j.val ≤ b
  have support : ∑ j ∈ s, f j = ∑ j, f j := by
    apply Finset.sum_subset (Finset.subset_univ _)
    intro j hj out
    exact far j (lt_of_not_ge fun le => out (Finset.mem_filter.mpr ⟨hj, le⟩))
  rw [← support]
  apply (Finset.sum_le_sum fun j _ => bound j).trans
  rw [Finset.sum_const, nsmul_eq_mul]
  apply mul_le_mul_of_nonneg_right _ hk
  exact_mod_cast card_near_le i b

/-- For a matrix of bandwidth `b`, it suffices to control each block
separately. At most `2*b+1` of them meet a given row or column. -/
theorem Banded.norm_le {b : ℕ} {K : ℝ} (h : Banded P b A) (hP : BlockResolution P)
    (hk : 0 ≤ K) (bound : ∀ i j, ‖P i * A * P j‖ ≤ K) : ‖A‖ ≤ (2 * (b : ℝ) + 1) * K := by
  apply hP.norm_le_of_sums (by positivity)
  · intro i
    exact sum_near_le i hk (bound i) (fun j far => by rw [h i j far, norm_zero])
  · intro j
    exact sum_near_le j hk (fun i => bound i j) (fun i far => by
      rw [Nat.dist_comm] at far
      rw [h i j far, norm_zero])

private theorem sum_two_near_le {K : ℝ} {b : ℕ} {f : Fin n → Fin n → ℝ}
    (i : Fin n) (hk : 0 ≤ K) (bound : ∀ j r, f j r ≤ K)
    (far : ∀ j r, b < Nat.dist i.val r.val ∨ b < Nat.dist r.val j.val → f j r = 0) :
    (∑ j, ∑ r, f j r) ≤ (2 * (b : ℝ) + 1) ^ 2 * K := by
  rw [Finset.sum_comm, sq, mul_assoc]
  refine sum_near_le (b := b) i (by positivity) ?_ ?_
  · intro r
    exact sum_near_le r hk (fun j => bound j r) fun j h => far j r (.inr h)
  · intro r h
    exact Finset.sum_eq_zero fun j _ => far j r (.inl h)

/-- If each summand at label `r` only connects blocks within `b`
of `r` on both sides, summing over all labels incurs only two factors
of `2*b+1`, independently of the number of labels. -/
theorem BlockResolution.norm_sum_le_of_support {b : ℕ} {K : ℝ}
    {V : Fin n → Matrix ι ι ℂ} (hP : BlockResolution P)
    (hk : 0 ≤ K) (bound : ∀ r i j, ‖P i * V r * P j‖ ≤ K)
    (far : ∀ r i j, b < Nat.dist i.val r.val ∨ b < Nat.dist r.val j.val →
      P i * V r * P j = 0) : ‖∑ r, V r‖ ≤ (2 * (b : ℝ) + 1) ^ 2 * K := by
  have block (i j : Fin n) :
      ‖P i * (∑ r, V r) * P j‖ ≤ ∑ r, ‖P i * V r * P j‖ := by
    rw [Finset.mul_sum, Finset.sum_mul]
    exact norm_sum_le _ _
  apply hP.norm_le_of_sums (by positivity)
  · intro i
    apply (Finset.sum_le_sum fun j _ => block i j).trans
    refine sum_two_near_le i hk (fun j r => bound r i j) ?_
    exact fun j r h => by rw [far r i j h, norm_zero]
  · intro j
    apply (Finset.sum_le_sum fun i _ => block i j).trans
    refine sum_two_near_le j hk (fun i r => bound r i j) ?_
    intro i r h
    rw [Nat.dist_comm j.val, Nat.dist_comm r.val i.val, or_comm] at h
    rw [far r i j h, norm_zero]

theorem BlockResolution.block_norm_le (hP : BlockResolution P)
    (i j : Fin n) (A : Matrix ι ι ℂ) : ‖P i * A * P j‖ ≤ ‖A‖ := by
  calc
    _ ≤ ‖P i * A‖ * ‖P j‖ := norm_mul_le _ _
    _ ≤ (‖P i‖ * ‖A‖) * ‖P j‖ :=
      mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)
    _ ≤ (1 * ‖A‖) * 1 := by
      exact mul_le_mul (mul_le_mul_of_nonneg_right (hP.norm_le_one i) (norm_nonneg _))
        (hP.norm_le_one j) (norm_nonneg _) (by positivity)
    _ = _ := by rw [one_mul, mul_one]

end
end Lean4QIntegrability.MatrixPath
