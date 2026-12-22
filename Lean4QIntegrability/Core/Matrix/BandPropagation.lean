module

public import Lean4QIntegrability.Core.Matrix.BandGronwall
public import Lean4QIntegrability.Core.Matrix.BandMoment
import Mathlib.Tactic.Ring

/-! # Propagation under an exponentially decaying skew-adjoint generator -/

namespace Lean4QIntegrability.MatrixPath

open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {P : Fin n → Matrix ι ι ℂ} {C a t : ℝ}

local notation (name := bandPropagationAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)

private theorem real_adjoint (M : Matrix ι ι ℂ) (x y : EuclideanSpace ℂ ι) :
    inner ℝ (T M x) y = inner ℝ x (T (star M) y) := by
  have h (u v : EuclideanSpace ℂ ι) : inner ℝ u v = RCLike.re (inner ℂ u v) := by
    linarith only [norm_add_sq (𝕜 := ℂ) u v, norm_add_sq_real u v]
  rw [h, h x, map_star, ContinuousLinearMap.star_eq_adjoint,
    ContinuousLinearMap.adjoint_inner_right]

private theorem skew_inner {M : Matrix ι ι ℂ} (skew : star M = -M)
    (y : EuclideanSpace ℂ ι) : inner ℝ y (T M y) = 0 := by
  have hz := real_adjoint M y y
  rw [skew, map_neg, _root_.neg_apply, inner_neg_right, real_inner_comm] at hz
  linarith

private theorem mul_action (M N : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι) :
    T (M * N) z = T M (T N z) := by rw [map_mul]; rfl

private theorem block_inner (hP : BlockResolution P) (M : Matrix ι ι ℂ)
    (y : EuclideanSpace ℂ ι) (i j : Fin n) :
    inner ℝ y (T (P i * M * P j) y) ≤
      ‖P i * M * P j‖ * ‖T (P i) y‖ * ‖T (P j) y‖ := by
  have h : inner ℝ (T (P i) y) (T (P i * M * P j) (T (P j) y)) =
      inner ℝ y (T (P i * M * P j) y) := by
    rw [real_adjoint, (hP.hermitian i).isSelfAdjoint.star_eq, ← mul_action, ← mul_action,
      ← mul_assoc (P i), ← mul_assoc (P i), hP.mul_self, mul_assoc (P i * M), hP.mul_self]
  rw [← h]
  refine (real_inner_le_norm _ _).trans ?_
  have le := (T (P i * M * P j)).le_opNorm (T (P j) y)
  rw [Matrix.l2_opNorm_toEuclideanCLM] at le
  exact (mul_le_mul_of_nonneg_left le (norm_nonneg _)).trans (le_of_eq (by ring))

private theorem weight_change (hP : BlockResolution P) (M : Matrix ι ι ℂ)
    (t : ℝ) (i j : Fin n) :
    ‖P i * (bandWeight P t * M * bandWeight P (-t) - M) * P j‖ =
      |Real.exp (t * ((i.val : ℝ) - j.val)) - 1| * ‖P i * M * P j‖ := by
  rw [mul_sub, sub_mul, ← mul_assoc (P i), ← mul_assoc (P i),
    mul_assoc (P i * bandWeight P t * M), hP.mul_bandWeight, hP.bandWeight_mul,
    smul_mul_assoc, smul_mul_assoc, mul_smul_comm, smul_smul, ← Real.exp_add,
    neg_mul, ← sub_eq_add_neg, ← mul_sub, ← Real.norm_eq_abs, ← norm_smul,
    sub_smul, one_smul]

/-- The skew-adjoint part cancels from the real quadratic form. The
remaining block estimate is uniform over the ranks and number of blocks. -/
public theorem BlockResolution.inner_bandWeight_le (hP : BlockResolution P)
    (hC : 0 ≤ C) (ha : 0 < a) (ht : 0 ≤ t) (small : t ≤ a / 2)
    {M : Matrix ι ι ℂ} (skew : star M = -M)
    (bound : ∀ i j, ‖P i * M * P j‖ ≤ C * (1 + (i.val : ℝ) + j.val) *
      Real.exp (-a * Nat.dist i.val j.val))
    (y : EuclideanSpace ℂ ι) :
    inner ℝ y (T (bandWeight P t * M * bandWeight P (-t)) y) ≤
      bandFlowRate C a * ‖y‖ ^ 2 +
        bandFlowRate C a * t * (∑ i, (i.val : ℝ) * ‖T (P i) y‖ ^ 2) := by
  let E := bandWeight P t * M * bandWeight P (-t) - M
  have cancel : inner ℝ y (T (bandWeight P t * M * bandWeight P (-t)) y) =
      inner ℝ y (T E y) := by
    unfold E
    rw [map_sub, _root_.sub_apply, inner_sub_right,
      skew_inner skew, sub_zero]
  have decompose : E = ∑ i, ∑ j, P i * E * P j := by
    simp only [← Finset.mul_sum, ← Finset.sum_mul, hP.sum, mul_one, one_mul]
  have terms := bandFlowRate_sum_le hC ha ht small (fun i => ‖T (P i) y‖)
    (fun _ => norm_nonneg _)
  rw [hP.sum_norm_sq] at terms
  apply le_trans _ terms
  rw [cancel, decompose]
  simp only [map_sum, _root_.sum_apply, inner_sum]
  refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
  apply (block_inner hP E y i j).trans
  unfold E
  rw [weight_change hP]
  gcongr
  exact bound i j

/-- A solution of a skew-adjoint evolution with linear block growth and
exponential distance decay preserves a positive radius whenever the initial radius is positive. -/
public theorem BlockResolution.norm_bandWeight_flow_le (hP : BlockResolution P)
    (hC : 0 ≤ C) (ha : 0 < a)
    {A : ℝ → Matrix ι ι ℂ} {x : ℝ → EuclideanSpace ℂ ι} {B s t₀ : ℝ}
    (ht₀ : 0 ≤ t₀) (small : t₀ ≤ a / 2)
    (hx : ∀ u ∈ Icc 0 B, HasDerivWithinAt x (T (A u) (x u)) (Icc 0 B) u)
    (skew : ∀ u ∈ Icc 0 B, star (A u) = -A u)
    (bound : ∀ u ∈ Icc 0 B, ∀ i j, ‖P i * A u * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (hs : s ∈ Icc 0 B) :
    ‖T (bandWeight P (t₀ * Real.exp (-bandFlowRate C a * s))) (x s)‖ ≤
      Real.exp (bandFlowRate C a * s) * ‖T (bandWeight P t₀) (x 0)‖ := by
  apply hP.norm_bandWeight_flow_le_of_inner (bandFlowRate_nonneg hC a) ht₀ hx _ hs
  intro u hu t ht y
  exact hP.inner_bandWeight_le hC ha ht.1 (ht.2.trans small) (skew u hu) (bound u hu) y

end Lean4QIntegrability.MatrixPath
