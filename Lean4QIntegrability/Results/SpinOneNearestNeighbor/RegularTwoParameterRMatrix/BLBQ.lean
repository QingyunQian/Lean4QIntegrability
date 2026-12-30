module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Uls
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.Tb
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.PureBiquadratic
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Yang
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Difference-form R matrices for the bilinear–biquadratic spin-one chain

We use the spectral variable `z = 2it(u-v)`. Scalar normalizations of each
braid solution restore the scalar term of the bond density in the model.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open ReshetikhinCondition (swapDensity leftBond rightBond)
open BLBQ
open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-- Transport an entire difference solution to all nonzero scales on the specified line.
The two selected basis vectors differ at both sites, detecting the strict part. -/
private theorem claim (x : ℝ) (M : ℂ → Bond) (A : Bond) (c : ℂ)
    (h : Solution M A)
    (he : ((x : ℂ) + 1) • swapDensity 3 + (1 - (x : ℂ)) • singlet -
      (2 / 3 : ℂ) • (1 : Bond) = (2 : ℂ) • (A + c • (1 : Bond)))
    (s r : Fin 2 → Fin 3) (h₀ : s 0 ≠ r 0) (h₁ : s 1 ≠ r 1) (hn : A s r ≠ 0) :
    Claim periodic criterion (fun (p : Parameters) =>
      ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange x 1 ∧ p.v = 0) where
  nonempty := ⟨⟨blbqExchange x 1, 0⟩, 1, one_ne_zero, by simp, rfl⟩
  applicable (p : Parameters) hp := by
    obtain ⟨_, _, _, hv⟩ := hp
    refine ⟨⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      bondDensity p, generates p hv⟩, ?_⟩
    intro h₁
    exact False.elim (by change 2 ≤ 1 at h₁; omega)
  satisfies (p : Parameters) hp := by
    obtain ⟨t, ht, hK, hv⟩ := hp
    let S : ℂ → Bond := fun z => (1 + c * z) • M z
    have hs : Solution S (A + c • (1 : Bond)) := h.shift c
    have eq (v : ℝ) : density (scaled S (2 * t)) v = bondDensity p := by
      rw [hs.density_eq, exchange_eq p hK, he, smul_smul]
      push_cast
      rw [mul_comm]
    refine ⟨1, one_pos, scaled S (2 * t), ?_, ?_, fun u _ v _ w _ => hs.braid_scaled _ u v w,
      ?_, ?_, ?_⟩
    · intro z _
      have d : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.I * ((2 * t : ℝ) : ℂ) * (p.1 - p.2)) z :=
        analyticAt_const.mul (analyticAt_fst.sub analyticAt_snd)
      exact (hs.analytic _).comp d
    · intro z _
      simp only [scaled, sub_self, mul_zero, hs.regular]
      rfl
    · intro v _
      change (density (scaled S (2 * t)) v).IsHermitian
      rw [eq]
      exact bondDensity_isHermitian p
    · erw [eq 0]
      exact generates p hv
    · change GeneralizedReshetikhinCondition.strictPart (density (scaled S (2 * t)) 0) ≠ 0
      rw [hs.density_eq]
      refine strict_ne s r h₀ h₁ ?_
      have hsr : s ≠ r := fun e => h₀ (congrFun e 0)
      simp [Matrix.smul_apply, hsr, ht, hn]

/-- The Yang solution with the linear scalar normalization `1-z/3`. -/
public theorem periodicULS : Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.uls :=
  claim 1 yang (swapDensity 3) (-1/3) yang_solution (by norm_num; module)
    ![1, 0] ![0, 1] (by decide) (by decide) (by simp [swapDensity])

/-! ### Takhtajan–Babujian

The polynomial below clears the denominator in the coefficient of `singlet`.
This contributes `-2 I` to the derivative before scalar normalization.
-/

private def rational (z : ℂ) : Bond :=
  (1 + (-2) * z) • (1 + (-z) • swapDensity 3) + (2 * z) • singlet

private def tbTangent : Bond :=
  (-2 : ℂ) • (1 : Bond) + (-1 : ℂ) • swapDensity 3 + (2 : ℂ) • singlet

private theorem rational_braid : AdditiveBraid rational := by
  intro x y
  simp only [rational, left_add, right_add, left_scale, right_scale, left_one, right_one]
  apply columns
  intro i j k
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, leftP, rightP, leftE, rightE,
    leftE_same, rightE_same, leftE_cross, rightE_cross, leftE₁₃, rightE₁₃,
    leftP₁₂, leftP₁₃, leftP₂₃, rightP₁₂, rightP₁₃, rightP₂₃, form_symm]
  module

private theorem rational_solution : Solution rational tbTangent where
  analytic _ :=
    ((analyticAt_const.add (analyticAt_const.mul analyticAt_id)).smul
      (analyticAt_const.add (analyticAt_id.neg.smul analyticAt_const))).add
      ((analyticAt_const.mul analyticAt_id).smul analyticAt_const)
  regular := by simp [rational]
  braid := rational_braid
  tangent := by
    have d := hasDerivAt_id' (0 : ℂ)
    have a := (d.const_mul (-2)).const_add 1
    have b := (d.neg.smul_const (swapDensity 3)).const_add (1 : Bond)
    have c := (d.const_mul 2).smul_const singlet
    convert (a.smul b).add c using 1
    all_goals first | rfl | (simp [tbTangent]; abel)

public theorem periodicTB : Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.tb :=
  claim (-3) rational tbTangent (5/3) rational_solution (by norm_num [tbTangent]; module)
    ![1, 0] ![0, 1] (by decide) (by decide) (by
      have hn : (![1, 0] : Fin 2 → Fin 3) ≠ ![0, 1] := by decide
      simp [tbTangent, singlet, form, swapDensity, hn])

/-! ### Pure biquadratic exchange

Write the two scalar coefficients before normalization as `f` and `g`. Their
addition laws match the singlet contractions with loop coefficient 3.
-/

private def f (a b z : ℂ) := a * Complex.exp (b * z) - b * Complex.exp (a * z)

private def g (a b z : ℂ) := Complex.exp (a * z) - Complex.exp (b * z)

private def tl (a b z : ℂ) : Bond := f a b z • (1 : Bond) + g a b z • singlet

private theorem tl_braid {a b : ℂ} (sum : a + b = 3) (prod : a * b = 1) :
    AdditiveBraid (tl a b) := by
  intro x y
  have hf : f a b x * f a b y - g a b x * g a b y = (a - b) * f a b (x + y) := by
    rw [← one_mul (g a b x * g a b y), ← prod]
    simp only [f, g, mul_add, Complex.exp_add]
    ring
  have hg : g a b x * f a b y + f a b x * g a b y + 3 * g a b x * g a b y =
      (a - b) * g a b (x + y) := by
    rw [← sum]
    simp only [f, g, mul_add, Complex.exp_add]
    ring
  simp only [tl, left_add, right_add, left_scale, right_scale, left_one, right_one]
  apply columns
  intro i j k
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, leftE, rightE, leftE_same, rightE_same, leftE_cross,
    rightE_cross]
  apply sub_eq_zero.mp
  calc
    _ = (f a b (x + y) * (g a b x * f a b y + f a b x * g a b y + 3 * g a b x * g a b y) -
        g a b (x + y) * (f a b x * f a b y - g a b x * g a b y)) •
        (form j k • pair₂₃ i - form i j • pair₁₂ k) := by module
    _ = 0 := by rw [hf, hg]; module

private theorem tl_solution {a b : ℂ} (sum : a + b = 3) (prod : a * b = 1) (ne : a ≠ b) :
    Solution (fun z => (a - b)⁻¹ • tl a b z) singlet where
  analytic z := by
    have exp (c : ℂ) : AnalyticAt ℂ (fun w => Complex.exp (c * w)) z :=
      (analyticAt_const.mul analyticAt_id).cexp
    have af : AnalyticAt ℂ (f a b) z :=
      (analyticAt_const.mul (exp b)).sub (analyticAt_const.mul (exp a))
    have ag : AnalyticAt ℂ (g a b) z := (exp a).sub (exp b)
    have ct (A : Bond) : AnalyticAt ℂ (fun _ : ℂ => A) z := analyticAt_const
    have c : AnalyticAt ℂ (fun _ : ℂ => (a - b)⁻¹) z := analyticAt_const
    exact c.smul ((af.smul (ct 1)).add (ag.smul (ct singlet)))
  regular := by simp [tl, f, g, smul_smul, sub_ne_zero.mpr ne]
  braid := (tl_braid sum prod).smul (fun _ => (a - b)⁻¹)
  tangent := by
    have d (c : ℂ) : HasDerivAt (fun z => Complex.exp (c * z)) c 0 := by
      simpa using ((hasDerivAt_id' (0 : ℂ)).const_mul c).cexp
    have e : HasDerivAt (f a b) 0 0 := by
      convert ((d b).const_mul a).sub ((d a).const_mul b) using 1
      all_goals first | rfl | ring
    have k : HasDerivAt (g a b) (a - b) 0 := (d a).sub (d b)
    have m := ((e.smul_const (1 : Bond)).add (k.smul_const singlet)).const_smul ((a - b)⁻¹)
    convert m using 1
    all_goals first | rfl | simp [smul_smul, sub_ne_zero.mpr ne]

public theorem periodicPureBiquadratic :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.pureBiquadratic := by
  let d : ℂ := (Real.sqrt 5 : ℝ)
  have ds : d ^ 2 = 5 := by
    unfold d
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  let a := (3 + d) / 2
  let b := (3 - d) / 2
  have sum : a + b = 3 := by unfold a b; ring
  have prod : a * b = 1 := by unfold a b; linear_combination -ds / 4
  have ne : a ≠ b := by
    intro eq
    have h : d = 0 := by unfold a b at eq; linear_combination eq
    norm_num [h] at ds
  exact claim (-1) _ singlet (-1/3) (tl_solution sum prod ne) (by norm_num; module)
    ![2, 0] ![0, 2] (by decide) (by decide) (by simp [singlet, form])

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
