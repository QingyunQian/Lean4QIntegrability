module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Difference
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.SplitBond
import Mathlib.Analysis.Analytic.Constructions

/-! # Applying an analytic difference solution to a periodic split bond -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
  (splitBond splitBond_generates split_applicable)
open scoped Matrix.Norms.Operator

noncomputable section

theorem applicable (p : Parameters) : Applicable (periodic.family p) := by
  refine ⟨split_applicable p, ?_⟩
  intro h
  change 2 ≤ 1 at h
  omega

theorem Solution.for_density {M : ℂ → Bond} {A : Bond} (h : Solution M A)
    (p : Parameters) {J : ℝ} (hJ : J ≠ 0) (c : ℂ)
    {H : Bond} (gen : ReshetikhinCondition.IsBondDensity (periodic.family p) H)
    (eq : H = (J : ℂ) • (A + c • (1 : Bond)))
    (s r : Fin 2 → Fin 3) (h₀ : s 0 ≠ r 0) (h₁ : s 1 ≠ r 1) (hn : A s r ≠ 0) :
    Satisfies (periodic.family p) := by
  let T := fun z => (1 + c * z) • M z
  have hs : Solution T (A + c • (1 : Bond)) := h.shift c
  have anchor (t : ℝ) : density (scaled T J) t = H := (hs.density_eq J t).trans eq.symm
  refine ⟨1, one_pos, scaled T J, ?_, ?_, fun u _ v _ w _ => hs.braid_scaled _ u v w, ?_, ?_, ?_⟩
  · intro z _
    have d : AnalyticAt ℂ (fun p : ℂ × ℂ => Complex.I * J * (p.1 - p.2)) z :=
      analyticAt_const.mul (analyticAt_fst.sub analyticAt_snd)
    exact (hs.analytic _).comp d
  · intro z _
    simp only [scaled, sub_self, mul_zero, hs.regular]
    rfl
  · intro t _
    change (density (scaled T J) t).IsHermitian
    rw [anchor]
    exact gen.1
  · erw [anchor 0]
    exact gen
  · change Lean4QIntegrability.GeneralizedReshetikhinCondition.strictPart
      (density (scaled T J) 0) ≠ 0
    rw [hs.density_eq]
    refine strict_ne s r h₀ h₁ ?_
    have hsr : s ≠ r := fun e => h₀ (congrFun e 0)
    simp [Matrix.smul_apply, hsr, hJ, hn]

theorem Solution.for_split {M : ℂ → Bond} {A : Bond} (h : Solution M A)
    (p : Parameters) {J : ℝ} (hJ : J ≠ 0) (c : ℂ)
    (eq : splitBond p = (J : ℂ) • (A + c • (1 : Bond)))
    (s r : Fin 2 → Fin 3) (h₀ : s 0 ≠ r 0) (h₁ : s 1 ≠ r 1) (hn : A s r ≠ 0) :
    Satisfies (periodic.family p) :=
  h.for_density p hJ c (splitBond_generates p) eq s r h₀ h₁ hn

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
