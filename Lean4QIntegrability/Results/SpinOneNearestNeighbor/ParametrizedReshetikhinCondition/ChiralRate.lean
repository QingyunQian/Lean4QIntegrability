module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ParametrizedReshetikhinCondition.ChiralArrow
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralAngles
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# The velocity of the field through a cubic clock spectrum
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Clock (cycle act up down)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix
open Super (x xsq fp fm middle mark apply_cycle ud du uu dd cycle_comm)

namespace Parametric

def rt : ℂ := ↑(Real.sqrt 3)
theorem rsq : rt ^ 2 = 3 := by
  rw [rt, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
  norm_num

structure Balance (f : Site → ℂ) (a d β : ℂ) : Prop where
  quad : ∀ i, (dx f i) ^ 2 = 12 * d - 3 * (z f i) ^ 2
  shift : ∀ i, (z f i) ^ 2 + a * z f i + (2 / 3) * β * dx f i = 2 * d

theorem balanced {w y : ℝ} {a d β : ℂ}
    (h : (y : ℂ) ^ 2 + 3 * (w : ℂ) ^ 2 = 3 * d)
    (p : a * (w : ℂ) - (2 / 3) * β * y = 2 * (w : ℂ) ^ 2 - d)
    (q : a * (y : ℂ) + 2 * β * w = -2 * (w : ℂ) * y) :
    Balance (weight y w) a d β := by
  constructor
  · intro i
    fin_cases i <;> simp [dx, z, weight, up, down] <;> linear_combination 4 * h
  · intro i
    fin_cases i <;> simp [dx, z, weight, up, down]
    · linear_combination h + p - q
    · linear_combination h + p + q
    · linear_combination -2 * p

theorem velocity_field {w y u v : ℝ} {γ : ℂ}
    (p : (u : ℂ) = -rt * γ * w) (q : (v : ℂ) = rt * γ * y / 3) (i : Site) :
    dx (weight u v) i = rt * γ * z (weight y w) i := by
  fin_cases i <;> simp [dx, z, weight, up, down, p, q] <;> ring

theorem test_of {f g : Site → ℂ} {a d β γ b c : ℂ} (h : Balance f a d β)
    (j : ∀ i, dx g i = rt * γ * z f i)
    (e : c ^ 2 = b * (-a + (2 / 3) * Complex.I * rt * γ)) (i : Site) :
    Test f g b c (Complex.I * β * b) d i := by
  unfold Test
  rw [h.quad i, j i, e, show (z f i) ^ 2 = 2 * d - a * z f i - (2 / 3) * β * dx f i by
    linear_combination h.shift i]
  linear_combination 2 * β * b * dx f i * Complex.I_sq

theorem test_conj {f g : Site → ℂ} {b c u d : ℂ} (h : ∀ i, Test f g b c u d i)
    (f₁ : ∀ i, star (f i) = f i) (g₁ : ∀ i, star (g i) = g i)
    (bc : star b = c) (rd : star d = d) (i : Site) :
    Test f (-g) c b (-star u) d i := by
  have t := congrArg (star : ℂ → ℂ) (h i)
  have cb : star c = b := by rw [← bc, star_star]
  have si : star Complex.I = -Complex.I := by simp
  unfold Test dx z at *
  simp only [star_add, star_mul, star_pow, star_sub, star_ofNat, f₁, g₁, bc, cb, si, rd] at t
  simp only [Pi.neg_apply]
  linear_combination t

end Parametric

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
