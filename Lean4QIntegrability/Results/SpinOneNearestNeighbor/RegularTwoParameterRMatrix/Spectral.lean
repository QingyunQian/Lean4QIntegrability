module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Entire scalar weights for the six-vertex solution

Use the differential normalization C(0) = 1, S'(0) = 1. Taking S to be
the identity at zero frequency includes both rational limits.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Spectral

noncomputable section

open Complex (exp)

def C (k z : ℂ) : ℂ := (exp (k * z) + exp (-(k * z))) / 2

def S (k z : ℂ) : ℂ :=
  if k = 0 then z else (exp (k * z) - exp (-(k * z))) / (2 * k)

def F (k x z : ℂ) : ℂ := C k z + x * S k z

@[simp] theorem C_zero (k : ℂ) : C k 0 = 1 := by norm_num [C]
@[simp] theorem S_zero (k : ℂ) : S k 0 = 0 := by simp [S]
@[simp] theorem F_zero (k x : ℂ) : F k x 0 = 1 := by simp [F]

theorem C_analytic (k z : ℂ) : AnalyticAt ℂ (C k) z := by
  have h : AnalyticAt ℂ (fun t => k * t) z := analyticAt_const.mul analyticAt_id
  exact (h.cexp.add h.neg.cexp).div_const

theorem S_analytic (k z : ℂ) : AnalyticAt ℂ (S k) z := by
  have h : AnalyticAt ℂ (fun t => k * t) z := analyticAt_const.mul analyticAt_id
  by_cases hk : k = 0
  · rw [show S k = id by funext t; simp [S, hk]]
    exact analyticAt_id
  · rw [show S k = fun t => (exp (k * t) - exp (-(k * t))) / (2 * k) by
      funext t; simp only [S, ite_eq_right hk]]
    exact (h.cexp.sub h.neg.cexp).div_const

theorem F_analytic (k x z : ℂ) : AnalyticAt ℂ (F k x) z :=
  (C_analytic k z).add (analyticAt_const.mul (S_analytic k z))

theorem C_tangent (k : ℂ) : HasDerivAt (C k) 0 0 := by
  have h := (hasDerivAt_id' (0 : ℂ)).const_mul k
  convert (h.cexp.add h.neg.cexp).div_const 2 using 1
  · rfl
  · simp

theorem S_tangent (k : ℂ) : HasDerivAt (S k) 1 0 := by
  have h := (hasDerivAt_id' (0 : ℂ)).const_mul k
  by_cases hk : k = 0
  · rw [show S k = id by funext t; simp [S, hk]]
    exact hasDerivAt_id' _
  · have e : S k = fun z => (exp (k * z) - exp (-(k * z))) / (2 * k) := by
      funext z
      simp only [S, ite_eq_right hk]
    rw [e]
    convert (h.cexp.sub h.neg.cexp).div_const (2 * k) using 1
    simp
    field_simp
    ring

theorem F_tangent (k x : ℂ) : HasDerivAt (F k x) x 0 := by
  have h := (C_tangent k).add ((S_tangent k).const_mul x)
  rw [mul_one, zero_add] at h
  exact h

theorem C_add (k z w : ℂ) :
    C k (z + w) = C k z * C k w + k ^ 2 * S k z * S k w := by
  by_cases hk : k = 0
  · norm_num [hk, C]
  simp only [C, S, ite_eq_right hk, mul_add, neg_add, Complex.exp_add]
  field_simp
  ring

theorem S_add (k z w : ℂ) :
    S k (z + w) = C k z * S k w + S k z * C k w := by
  by_cases hk : k = 0
  · norm_num [hk, C, S]
    ring
  simp only [C, S, ite_eq_right hk, mul_add, neg_add, Complex.exp_add]
  field_simp
  ring

theorem norm (k z : ℂ) : C k z ^ 2 - k ^ 2 * S k z ^ 2 = 1 := by
  by_cases hk : k = 0
  · norm_num [hk, C]
  calc
    _ = exp (k * z) * exp (-(k * z)) := by
      simp only [C, S, ite_eq_right hk]
      field_simp
      ring
    _ = 1 := by rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]

theorem FF {k x : ℂ} (hk : k ^ 2 = x ^ 2 - 1) (z w : ℂ) :
    F k x z * F k x w - F k x (z + w) - S k z * S k w = 0 := by
  simp only [F, C_add, S_add, hk]
  ring

theorem FS (k x z w : ℂ) :
    F k x z * S k (z + w) - F k x (z + w) * S k z - S k w = 0 := by
  simp only [F, C_add, S_add]
  linear_combination S k w * norm k z

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Spectral
