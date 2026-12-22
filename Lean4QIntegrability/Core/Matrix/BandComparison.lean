module

public import Lean4QIntegrability.Core.Matrix.BandTruncation
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.Ring

/-! # Comparing a skew-adjoint evolution with its block truncation

The comparison uses a differentiable upper barrier for the square of
the norm. This avoids dividing by the difference of the solutions when
they agree, including at the initial point. -/

namespace Lean4QIntegrability.MatrixPath

open Matrix Set

variable {s B : ℝ}

private theorem norm_le_linear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {z v : ℝ → E} {R : ℝ} (hR : 0 ≤ R)
    (dz : ∀ u ∈ Icc 0 B, HasDerivWithinAt z (v u) (Icc 0 B) u)
    (cost : ∀ u ∈ Icc 0 B, inner ℝ (z u) (v u) ≤ R * ‖z u‖)
    (hs : s ∈ Icc 0 B) : ‖z s‖ ≤ ‖z 0‖ + s * R := by
  have sq : ∀ u ∈ Icc 0 B, HasDerivWithinAt (fun t => ‖z t‖ ^ 2)
      (2 * inner ℝ (z u) (v u)) (Icc 0 B) u := fun u hu => (dz u hu).norm_sq
  have hc : ContinuousOn (fun t => ‖z t‖ ^ 2) (Icc 0 B) :=
    fun u hu => (sq u hu).continuousWithinAt
  have hd (u : ℝ) (hu : u ∈ Ico 0 B) :
      HasDerivWithinAt (fun t => ‖z t‖ ^ 2)
        (2 * inner ℝ (z u) (v u)) (Ici u) u :=
    (sq u (Ico_subset_Icc_self hu)).mono_of_mem_nhdsWithin (Icc_mem_nhdsGE_of_mem hu)
  have estimate (δ : ℝ) (hδ : δ ∈ Ioi (0 : ℝ)) : ‖z s‖ ≤ ‖z 0‖ + δ + s * (R + δ) := by
    have pos : 0 < δ := hδ
    let g := fun u => ‖z 0‖ + δ + u * (R + δ)
    have dp (u : ℝ) : HasDerivAt (fun t => g t ^ 2) (2 * g u * (R + δ)) u := by
      have d : HasDerivAt g (R + δ) u := by
        simpa only [one_mul] using ((hasDerivAt_id' u).mul_const (R + δ)).const_add (‖z 0‖ + δ)
      simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using d.fun_pow 2
    have hg (u : ℝ) (hu : 0 ≤ u) : 0 < g u := by unfold g; positivity
    apply (sq_le_sq₀ (norm_nonneg _) (hg s hs.1).le).mp
    refine image_le_of_deriv_right_lt_deriv_boundary hc hd ?_ dp ?_ hs
    · exact pow_le_pow_left₀ (norm_nonneg _) (by simp [g, pos.le]) 2
    · intro u hu eq
      have same := (sq_eq_sq₀ (norm_nonneg _) (hg u hu.1).le).mp eq
      have h := cost u (Ico_subset_Icc_self hu)
      rw [same] at h
      linarith only [h, mul_pos pos (hg u hu.1)]
  have last : ‖z s‖ ≤ (fun δ => ‖z 0‖ + δ + s * (R + δ)) (0 : ℝ) := by
    have hc : Continuous fun δ => ‖z 0‖ + δ + s * (R + δ) := by fun_prop
    have hh := continuousWithinAt_const.closure_le
      (show (0 : ℝ) ∈ closure (Ioi 0) by simp [closure_Ioi]) hc.continuousWithinAt estimate
    exact hh
  simpa using last

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A D : ℝ → Matrix ι ι ℂ} {x y : ℝ → EuclideanSpace ℂ ι}

local notation (name := comparisonAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)

private theorem skew_inner {M : Matrix ι ι ℂ} (h : star M = -M)
    (w : EuclideanSpace ℂ ι) : inner ℝ w (T M w) = 0 := by
  have z := ContinuousLinearMap.adjoint_inner_right (T M) w w
  rw [← ContinuousLinearMap.star_eq_adjoint, ← map_star, h, map_neg, _root_.neg_apply,
    inner_neg_right] at z
  have r := congrArg (RCLike.re : ℂ → ℝ) z
  rw [map_neg, inner_re_symm (T M w)] at r
  linarith only [r, norm_add_sq (𝕜 := ℂ) w (T M w), norm_add_sq_real w (T M w)]

/-- A skew-adjoint generator gives a nonincreasing norm, including at the endpoints. -/
public theorem norm_flow_le_of_skew
    (hx : ∀ u ∈ Icc 0 B, HasDerivWithinAt x (T (A u) (x u)) (Icc 0 B) u)
    (skew : ∀ u ∈ Icc 0 B, star (A u) = -A u)
    (hs : s ∈ Icc 0 B) : ‖x s‖ ≤ ‖x 0‖ := by
  simpa only [mul_zero, add_zero] using norm_le_linear (R := 0) le_rfl hx
    (fun u hu => by rw [skew_inner (skew u hu), zero_mul]) hs

/-- Only the second generator must be skew-adjoint. The difference of
the generators acts on the first trajectory in the error term. -/
public theorem norm_sub_flow_le_of_skew
    (hx : ∀ u ∈ Icc 0 B, HasDerivWithinAt x (T (A u) (x u)) (Icc 0 B) u)
    (hy : ∀ u ∈ Icc 0 B, HasDerivWithinAt y (T (D u) (y u)) (Icc 0 B) u)
    (skew : ∀ u ∈ Icc 0 B, star (D u) = -D u)
    {R : ℝ} (hR : 0 ≤ R)
    (force : ∀ u ∈ Icc 0 B, ‖T (A u - D u) (x u)‖ ≤ R)
    (hs : s ∈ Icc 0 B) : ‖x s - y s‖ ≤ ‖x 0 - y 0‖ + s * R := by
  have hd := fun u hu => (hx u hu).sub (hy u hu)
  apply norm_le_linear hR hd _ hs
  intro u hu
  have split : T (A u) (x u) - T (D u) (y u) =
      T (D u) (x u - y u) + T (A u - D u) (x u) := by
    rw [map_sub, map_sub, _root_.sub_apply]
    abel
  rw [Pi.sub_apply, split, inner_add_right, skew_inner (skew u hu), zero_add, real_inner_comm]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right (force u hu) (norm_nonneg _))

open scoped Matrix.Norms.L2Operator

variable {n : ℕ} {P : Fin n → Matrix ι ι ℂ} {C a p M : ℝ}

private theorem mul_action (U V : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι) :
    T (U * V) z = T U (T V z) := by rw [map_mul]; rfl

/-- The error for equal initial data is linear in elapsed time. The
weight bound is required only on the full trajectory. -/
public theorem BlockResolution.norm_sub_bandTruncation_flow_le (hP : BlockResolution P)
    (hC : 0 ≤ C) (ha : 0 < a) (hp : 0 < p) (N : ℕ)
    (hx : ∀ u ∈ Icc 0 B, HasDerivWithinAt x (T (A u) (x u)) (Icc 0 B) u)
    (hy : ∀ u ∈ Icc 0 B,
      HasDerivWithinAt y (T (bandTruncation P N (A u)) (y u)) (Icc 0 B) u)
    (init : x 0 = y 0) (skew : ∀ u ∈ Icc 0 B, star (A u) = -A u)
    (bound : ∀ u ∈ Icc 0 B, ∀ i j, ‖P i * A u * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (weighted : ∀ u ∈ Icc 0 B, ‖T (bandWeight P p) (x u)‖ ≤ M)
    (hs : s ∈ Icc 0 B) :
    ‖x s - y s‖ ≤ s * bandTailBound C a p * Real.exp (-bandTailRate a p * N) * M := by
  let D := fun u => bandTruncation P N (A u)
  have hM := (norm_nonneg _).trans (weighted s hs)
  have hk := bandTailBound_nonneg hC ha hp
  have force (u : ℝ) (hu : u ∈ Icc 0 B) :
      ‖T (A u - D u) (x u)‖ ≤ bandTailBound C a p * Real.exp (-bandTailRate a p * N) * M := by
    have eq : T ((A u - D u) * bandWeight P (-p)) (T (bandWeight P p) (x u)) =
        T (A u - D u) (x u) := by
      rw [← mul_action, mul_assoc, ← hP.bandWeight_add, neg_add_cancel, hP.bandWeight_zero,
        Matrix.mul_one]
    rw [← eq]
    apply (ContinuousLinearMap.le_opNorm _ _).trans
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact mul_le_mul (hP.norm_sub_bandTruncation_mul_bandWeight_le hC ha hp (bound u hu) N)
      (weighted u hu) (norm_nonneg _) (by positivity)
  have h := norm_sub_flow_le_of_skew (D := D) hx hy
    (fun u hu => hP.bandTruncation_skew N (skew u hu)) (by positivity) force hs
  simpa only [init, sub_self, norm_zero, zero_add, mul_assoc] using h

end Lean4QIntegrability.MatrixPath
