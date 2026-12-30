module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Spectral
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.TwoColor
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# The analytic two-color solution

Each color may use its own diagonal derivative. They are related only by
the requirement that their squares agree. This includes either sign at the
middle level and the zero-frequency limit.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.XXC

open Spectral
open scoped Matrix.Norms.Operator

noncomputable section

def bare (k : ℂ) (x : Bool → ℂ) (z : ℂ) : Bond :=
  R (fun i => F k (x i) z) (S k z)

theorem solution (k : ℂ) (x : Bool → ℂ) (hk : ∀ i, k ^ 2 = x i ^ 2 - 1) :
    Solution (bare k x) (raw (x false) (x true) 1) where
  analytic z := by
    have e : bare k x = fun t =>
        1 + ((F k (x false) t - 1) • raw 1 0 0 + (F k (x true) t - 1) • raw 0 1 0 +
          S k t • raw 0 0 1) := by
      funext t
      rw [bare, R, linear]
    rw [e]
    exact analyticAt_const.add ((((F_analytic _ _ z).sub analyticAt_const).smul
      analyticAt_const |>.add (((F_analytic _ _ z).sub analyticAt_const).smul
        analyticAt_const)).add ((S_analytic _ z).smul analyticAt_const))
  regular := by
    rw [bare, R, linear]
    simp
  braid z w := by
    apply braid
    · exact fun i => FF (hk i) _ _
    · exact fun i => FS _ _ _ _
    · intro i
      rw [add_comm z w]
      exact FS _ _ _ _
  tangent := by
    have d₀ := ((F_tangent k (x false)).sub_const 1).smul_const (raw 1 0 0)
    have d₁ := ((F_tangent k (x true)).sub_const 1).smul_const (raw 0 1 0)
    have d₂ := (S_tangent k).smul_const (raw 0 0 1)
    have d := ((d₀.add d₁).add d₂).const_add (1 : Bond)
    convert d using 1
    · rfl
    · funext t
      rw [bare, R, linear]
      rfl
    rw [linear]

theorem exists_solution (x : Bool → ℂ) (he : x false ^ 2 = x true ^ 2) :
    ∃ M : ℂ → Bond, Solution M (raw (x false) (x true) 1) := by
  obtain ⟨k, hk⟩ := IsAlgClosed.exists_pow_nat_eq (x false ^ 2 - 1) (by decide : 0 < 2)
  refine ⟨bare k x, solution k x ?_⟩
  rintro (_ | _)
  · exact hk
  · rw [hk, he]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.XXC
