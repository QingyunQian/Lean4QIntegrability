module

public import Lean4QIntegrability.Core.Matrix.BandComparison
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Ring

/-! # Finite Picard approximations of vector evolutions

Each step integrates the preceding continuous approximation. The error
uses the norm of the exact trajectory and a factorial, without any
smallness assumption on the product of time and generator norm. -/

namespace Lean4QIntegrability.MatrixPath

open Matrix Set MeasureTheory
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ℝ → Matrix ι ι ℂ} {x : ℝ → EuclideanSpace ℂ ι}
variable {s B M R : ℝ}

local notation (name := picardAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)

/-- The zeroth approximation is the constant initial value. -/
@[expose] public noncomputable def picardVector (A : ℝ → Matrix ι ι ℂ)
    (v : EuclideanSpace ℂ ι) : ℕ → ℝ → EuclideanSpace ℂ ι
  | 0 => fun _ => v
  | k + 1 => fun t => v + ∫ u in (0 : ℝ)..t, T (A u) (picardVector A v k u)

private theorem action_continuousOn (ha : ContinuousOn A (Icc 0 B))
    (hx : ContinuousOn x (Icc 0 B)) :
    ContinuousOn (fun u => T (A u) (x u)) (Icc 0 B) := by
  have h : Continuous (fun M : Matrix ι ι ℂ => T M) :=
    (T).toAlgEquiv.toLinearEquiv.toLinearMap.continuous_of_finiteDimensional
  exact (h.comp_continuousOn ha).clm_apply hx

public theorem continuousOn_picardVector (ha : ContinuousOn A (Icc 0 B))
    (hB : 0 ≤ B) (v : EuclideanSpace ℂ ι) (k : ℕ) :
    ContinuousOn (picardVector A v k) (Icc 0 B) := by
  induction k with
  | zero => exact continuousOn_const
  | succ k ih =>
    have hint : IntervalIntegrable (fun u => T (A u) (picardVector A v k u)) volume 0 B :=
      (action_continuousOn ha ih).intervalIntegrable_of_Icc hB
    have hc := intervalIntegral.continuousOn_primitive_interval' hint left_mem_uIcc
    rw [uIcc_of_le hB] at hc
    exact continuousOn_const.add hc

private theorem integral_step {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : ℝ → E} (hs : 0 ≤ s) (k : ℕ)
    (bound : ∀ u ∈ Icc 0 s, ‖f u‖ ≤ M * (R * (M * u) ^ k / k.factorial)) :
    ‖∫ u in (0 : ℝ)..s, f u‖ ≤ R * (M * s) ^ (k + 1) / (k + 1).factorial := by
  let c := M * (R * M ^ k / k.factorial)
  have hg : IntervalIntegrable (fun u => c * u ^ k) volume 0 s :=
    (continuous_const.mul (continuous_id'.pow k)).intervalIntegrable _ _
  refine (intervalIntegral.norm_integral_le_of_norm_le hs
    (Filter.Eventually.of_forall fun u hu => ?_) hg).trans_eq ?_
  · exact (bound u (Ioc_subset_Icc_self hu)).trans_eq (by unfold c; rw [mul_pow]; ring)
  · rw [intervalIntegral.integral_const_mul, integral_pow, zero_pow (by omega : k + 1 ≠ 0),
      sub_zero, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow]
    unfold c
    simp only [div_eq_mul_inv, _root_.mul_inv_rev, pow_succ]
    ring

private theorem integral_flow (ha : ContinuousOn A (Icc 0 B))
    (hx : ∀ u ∈ Icc 0 B, HasDerivWithinAt x (T (A u) (x u)) (Icc 0 B) u)
    (hs : s ∈ Icc 0 B) :
    (∫ u in (0 : ℝ)..s, T (A u) (x u)) = x s - x 0 := by
  have hc : ContinuousOn x (Icc 0 B) := fun u hu => (hx u hu).continuousWithinAt
  have incl := Icc_subset_Icc (le_refl (0 : ℝ)) hs.2
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hs.1 (hc.mono incl) ?_
    (((action_continuousOn ha hc).mono incl).intervalIntegrable_of_Icc hs.1)
  intro u hu
  exact (hx u (incl (Ioo_subset_Icc_self hu))).hasDerivAt
    (Icc_mem_nhds hu.1 (hu.2.trans_le hs.2))

/-- Factorial approximation error at each time. The constant `R`
bounds the exact solution, not its iterates. -/
public theorem norm_sub_picardVector_le (ha : ContinuousOn A (Icc 0 B))
    (hM : 0 ≤ M) (bound : ∀ u ∈ Icc 0 B, ‖A u‖ ≤ M)
    (hx : ∀ u ∈ Icc 0 B, HasDerivWithinAt x (T (A u) (x u)) (Icc 0 B) u)
    (radius : ∀ u ∈ Icc 0 B, ‖x u‖ ≤ R) (k : ℕ) (hs : s ∈ Icc 0 B) :
    ‖x s - picardVector A (x 0) k s‖ ≤ R * (M * s) ^ (k + 1) / (k + 1).factorial := by
  have act (u : ℝ) (hu : u ∈ Icc 0 B) (z : EuclideanSpace ℂ ι) :
      ‖T (A u) z‖ ≤ M * ‖z‖ :=
    (T (A u)).le_of_opNorm_le (by rw [Matrix.l2_opNorm_toEuclideanCLM]; exact bound u hu) z
  induction k generalizing s with
  | zero =>
    rw [picardVector, ← integral_flow ha hx hs]
    refine integral_step (M := M) (R := R) hs.1 0 ?_
    intro u hu
    have h := Icc_subset_Icc le_rfl hs.2 hu
    simpa using (act u h (x u)).trans (mul_le_mul_of_nonneg_left (radius u h) hM)
  | succ k ih =>
    have incl := Icc_subset_Icc (le_refl (0 : ℝ)) hs.2
    have hc : ContinuousOn x (Icc 0 B) := fun u hu => (hx u hu).continuousWithinAt
    have hq := continuousOn_picardVector ha (hs.1.trans hs.2) (x 0) k
    have eq : x s - picardVector A (x 0) (k + 1) s =
        ∫ u in (0 : ℝ)..s, T (A u) (x u - picardVector A (x 0) k u) := by
      simp only [picardVector, map_sub]
      rw [intervalIntegral.integral_sub
        (((action_continuousOn ha hc).mono incl).intervalIntegrable_of_Icc hs.1)
        (((action_continuousOn ha hq).mono incl).intervalIntegrable_of_Icc hs.1),
        integral_flow ha hx hs]
      abel
    rw [eq]
    refine integral_step (M := M) (R := R) hs.1 (k + 1) ?_
    intro u hu
    exact (act u (incl hu) _).trans (mul_le_mul_of_nonneg_left (ih (incl hu)) hM)

/-- A skew-adjoint solution uses the norm of its initial vector as the
radius. Replacing `s` by the interval endpoint gives a uniform bound. -/
public theorem norm_sub_picardVector_le_of_skew (ha : ContinuousOn A (Icc 0 B))
    (hM : 0 ≤ M) (bound : ∀ u ∈ Icc 0 B, ‖A u‖ ≤ M)
    (hx : ∀ u ∈ Icc 0 B, HasDerivWithinAt x (T (A u) (x u)) (Icc 0 B) u)
    (skew : ∀ u ∈ Icc 0 B, star (A u) = -A u) (k : ℕ) (hs : s ∈ Icc 0 B) :
    ‖x s - picardVector A (x 0) k s‖ ≤ ‖x 0‖ * (M * B) ^ (k + 1) / (k + 1).factorial := by
  refine (norm_sub_picardVector_le ha hM bound hx
    (fun _ hu => norm_flow_le_of_skew hx skew hu) k hs).trans ?_
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (mul_nonneg hM hs.1) (mul_le_mul_of_nonneg_left hs.2 hM) _)
    (norm_nonneg _)) (by positivity)

end Lean4QIntegrability.MatrixPath
