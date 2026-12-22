module

public import Lean4QIntegrability.Core.Matrix.BlockSchur
public import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Ring

/-! # Evolution in a decreasing exponential block weight

The rate in the quadratic form controls both the loss of exponential
weight and the possible growth of the norm. The equations only require
derivatives within the closed time interval. -/

namespace Lean4QIntegrability.MatrixPath

open Matrix Set
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {P : Fin n → Matrix ι ι ℂ} {A : ℝ → Matrix ι ι ℂ}
variable {x : ℝ → EuclideanSpace ℂ ι} {B K s t₀ : ℝ}

local notation (name := gronwallAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)

private theorem real_smul_action (M : Matrix ι ι ℂ) (r : ℝ) (z : EuclideanSpace ℂ ι) :
    T (r • M) z = r • T M z := by
  rw [← Complex.coe_smul, map_smul, _root_.smul_apply, Complex.coe_smul]

private theorem mul_action (M N : Matrix ι ι ℂ) (z : EuclideanSpace ℂ ι) :
    T (M * N) z = T M (T N z) := by rw [map_mul]; rfl

private theorem weight_action (P : Fin n → Matrix ι ι ℂ) (t : ℝ) (z : EuclideanSpace ℂ ι) :
    T (bandWeight P t) z = ∑ i, Real.exp (t * i.val) • T (P i) z := by
  rw [bandWeight, map_sum, _root_.sum_apply]
  exact Finset.sum_congr rfl fun _ _ => real_smul_action _ _ _

private theorem projection_inner (hP : BlockResolution P) (i : Fin n) (z : EuclideanSpace ℂ ι) :
    inner ℝ z (T (P i) z) = ‖T (P i) z‖ ^ 2 := by
  have eq : inner ℂ (T (P i) z) (T (P i) z) = inner ℂ z (T (P i) z) := by
    rw [← ContinuousLinearMap.adjoint_inner_right, ← ContinuousLinearMap.star_eq_adjoint,
      ← map_star, Matrix.star_eq_conjTranspose, (hP.hermitian i).eq, ← mul_action, hP.mul_self]
  have hC := norm_add_sq (𝕜 := ℂ) z (T (P i) z)
  rw [← eq, inner_self_eq_norm_sq] at hC
  linarith only [hC, norm_add_sq_real z (T (P i) z)]

private theorem weighted_derivative (hP : BlockResolution P) {r : ℝ → ℝ}
    (hr : HasDerivWithinAt r (-K * r s) (Icc 0 B) s)
    (hx : HasDerivWithinAt x (T (A s) (x s)) (Icc 0 B) s) :
    let y := fun u => T (bandWeight P (r u)) (x u)
    HasDerivWithinAt y
      (T (bandWeight P (r s) * A s * bandWeight P (-r s)) (y s) +
        (-K * r s) • (∑ i, (i.val : ℝ) • T (P i) (y s))) (Icc 0 B) s := by
  let y := fun u => T (bandWeight P (r u)) (x u)
  have h (i : Fin n) : HasDerivWithinAt (fun u => Real.exp (r u * i.val) • T (P i) (x u))
      (Real.exp (r s * i.val) • T (P i) (T (A s) (x s)) +
        (-K * r s) • ((i.val : ℝ) • T (P i) (y s))) (Icc 0 B) s := by
    have hp : HasDerivWithinAt (fun u => T (P i) (x u))
        (T (P i) (T (A s) (x s))) (Icc 0 B) s :=
      ((T (P i)).restrictScalars ℝ).hasFDerivAt.comp_hasDerivWithinAt s hx
    refine ((hr.mul_const (i.val : ℝ)).exp.smul hp).congr_deriv ?_
    dsimp only [y]
    rw [← mul_action (P i) (bandWeight P (r s)), hP.mul_bandWeight, real_smul_action, smul_smul, smul_smul]
    congr 2
    ring
  have all := HasDerivWithinAt.fun_sum (u := Finset.univ) (fun i _ => h i)
  simp only [Finset.sum_add_distrib, ← weight_action, ← Finset.smul_sum] at all
  dsimp only [y] at all ⊢
  rw [← mul_action, mul_assoc, mul_assoc, ← hP.bandWeight_add, neg_add_cancel,
    hP.bandWeight_zero, Matrix.mul_one, mul_action]
  exact all

private theorem norm_growth_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {y : ℝ → E}
    (hy : ∀ u ∈ Icc 0 B, ∃ z, HasDerivWithinAt y z (Icc 0 B) u ∧
      inner ℝ (y u) z ≤ K * ‖y u‖ ^ 2)
    (hs : s ∈ Icc 0 B) :
    ‖y s‖ ≤ Real.exp (K * s) * ‖y 0‖ := by
  let f := fun u => Real.exp (-(K * u)) * ‖y u‖
  have deriv_bound (u : ℝ) (hu : u ∈ Icc 0 B) :
      ∃ d, HasDerivWithinAt (fun t => (f t) ^ 2) d (Icc 0 B) u ∧ d ≤ 0 := by
    obtain ⟨z, dz, hz⟩ := hy u hu
    have de := ((hasDerivWithinAt_id u (Icc 0 B)).const_mul K).neg.exp
    have dv := (de.fun_smul dz).norm_sq
    simp only [Pi.neg_apply, id_eq, norm_smul, Real.norm_eq_abs,
      abs_of_pos (Real.exp_pos _), real_inner_smul_left, inner_add_right,
      real_inner_smul_right, real_inner_self_eq_norm_sq, mul_one] at dv
    refine ⟨_, dv, ?_⟩
    nlinarith only [mul_nonneg (sq_nonneg (Real.exp (-(K * u)))) (sub_nonneg.mpr hz)]
  have anti : AntitoneOn (fun t => (f t) ^ 2) (Icc 0 B) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc 0 B) (fun u hu => ?_) (fun u hu => ?_)
      (fun u hu => ?_)
    · exact (deriv_bound u hu).choose_spec.1.continuousWithinAt
    · exact (deriv_bound u (interior_subset hu)).choose_spec.1.differentiableWithinAt.mono
        interior_subset
    · obtain ⟨d, hd, hle⟩ := deriv_bound u (interior_subset hu)
      rw [(hd.hasDerivAt (mem_interior_iff_mem_nhds.mp hu)).deriv]
      exact hle
  have le := anti (show 0 ∈ Icc 0 B from ⟨le_rfl, hs.1.trans hs.2⟩) hs hs.1
  have pos (u : ℝ) : 0 ≤ f u := mul_nonneg (Real.exp_pos _).le (norm_nonneg _)
  have h := (sq_le_sq₀ (pos s) (pos 0)).mp le
  simpa only [f, mul_zero, neg_zero, Real.exp_zero, one_mul, Real.exp_neg, inv_one,
    inv_mul_le_iff₀ (Real.exp_pos _)] using h

/-- A linear bound on the weighted generator propagates an exponential
weight. The loss in the radius cancels the cost of the block labels. -/
public theorem BlockResolution.norm_bandWeight_flow_le_of_inner
    (hP : BlockResolution P) (hK : 0 ≤ K) (ht₀ : 0 ≤ t₀)
    (hx : ∀ u ∈ Icc 0 B, HasDerivWithinAt x (T (A u) (x u)) (Icc 0 B) u)
    (hinner : ∀ u ∈ Icc 0 B, ∀ t ∈ Icc 0 t₀, ∀ y : EuclideanSpace ℂ ι,
      inner ℝ y (T (bandWeight P t * A u * bandWeight P (-t)) y) ≤
        K * ‖y‖ ^ 2 + K * t * (∑ i, (i.val : ℝ) * ‖T (P i) y‖ ^ 2))
    (hs : s ∈ Icc 0 B) :
    ‖T (bandWeight P (t₀ * Real.exp (-K * s))) (x s)‖ ≤
      Real.exp (K * s) * ‖T (bandWeight P t₀) (x 0)‖ := by
  let r := fun u => t₀ * Real.exp (-K * u)
  let y := fun u => T (bandWeight P (r u)) (x u)
  have h (u : ℝ) (hu : u ∈ Icc 0 B) :
      ∃ z, HasDerivWithinAt y z (Icc 0 B) u ∧ inner ℝ (y u) z ≤ K * ‖y u‖ ^ 2 := by
    have ht : r u ∈ Icc 0 t₀ := by
      refine ⟨mul_nonneg ht₀ (Real.exp_pos _).le, mul_le_of_le_one_right ht₀ ?_⟩
      exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hK) hu.1)
    have hr : HasDerivWithinAt r (-K * r u) (Icc 0 B) u := by
      refine (((hasDerivWithinAt_id u (Icc 0 B)).const_mul (-K)).exp.const_mul t₀).congr_deriv ?_
      dsimp only [r, id_eq]
      ring
    refine ⟨_, weighted_derivative hP hr (hx u hu), ?_⟩
    rw [inner_add_right, real_inner_smul_right, inner_sum]
    simp only [real_inner_smul_right]
    have b := hinner u hu (r u) ht (y u)
    dsimp only [y] at b ⊢
    simp_rw [projection_inner hP]
    linarith only [b]
  simpa only [y, r, mul_zero, Real.exp_zero, mul_one] using norm_growth_le h hs

end Lean4QIntegrability.MatrixPath
