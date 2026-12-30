module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainRay
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainCrossing
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Two polynomial gates for the spin-one exchange

For the pure biquadratic point use a homogeneous Temperley–Lieb
parameter. The transformation u ↦ 1-u realizes crossing at every
spectral value. The rational gate has crossing u ↦ 1/2-u.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open BLBQ (form singlet columns leftE rightE leftP rightP leftE_same rightE_same
  leftE_cross rightE_cross leftE₁₃ rightE₁₃ leftP₁₂ leftP₁₃ leftP₂₃ rightP₁₂ rightP₁₃ rightP₂₃ form_symm)
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond swapDensity)
open Polynomial
open scoped Matrix

def weights (a b c : Poly) : Gate := Matrix.of fun s t =>
  a * C ((1 : Bond) s t) + b * C (swapDensity 3 s t) + c * C (singlet s t)

theorem weights_eval (a b c : Poly) (u : ℂ) :
    specialize (weights a b c) u = combination (eval u a) (eval u b) (eval u c) := by
  ext s t
  simp [specialize, weights, combination]

theorem weights_coeff (a b c : Poly) (n : ℕ) :
    PowerSeries.coeff n (series (weights a b c)) =
      combination (a.coeff n) (b.coeff n) (c.coeff n) := by
  ext s t
  simp [series, weights, combination, Polynomial.coeff_mul_C]

def rational (x : Poly) := weights (1 - C 2 * x) (C 2 * x ^ 2 - x) (C 2 * x)
def tl := weights (1 - X) 0 X
def tlExchange (x y : Poly) := weights (1 - x + C 2 * y - x * y) 0 (x - y)

theorem rational_eval (x : Poly) (u : ℂ) :
    specialize (rational x) u =
      combination (1 - 2 * eval u x) (2 * (eval u x) ^ 2 - eval u x) (2 * eval u x) := by
  simp [rational, weights_eval]

theorem tl_eval (u : ℂ) :
    specialize tl u = combination (1 - u) 0 u := by simp [tl, weights_eval]

theorem rational_regular : regular (rational X) := by
  rw [regular, rational, weights_coeff]
  norm_num [combination]

theorem tl_regular : regular tl := by
  rw [regular, tl, weights_coeff]
  norm_num [combination]

theorem rational_tangent :
    PowerSeries.coeff 1 (series (rational X)) = combination (-2) (-1) 2 := by
  rw [rational, weights_coeff]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one]
  norm_num [Polynomial.coeff_X_pow]

theorem tl_tangent :
    PowerSeries.coeff 1 (series tl) = combination (-1) 0 1 := by
  rw [tl, weights_coeff]
  simp only [Polynomial.coeff_sub, Polynomial.coeff_one]
  norm_num

theorem left_add (A B : Bond) : leftBond (A + B) = leftBond A + leftBond B :=
  Op.embed_add _ _ _

theorem right_add (A B : Bond) : rightBond (A + B) = rightBond A + rightBond B :=
  Op.embed_add _ _ _

theorem left_scale (c : ℂ) (A : Bond) : leftBond (c • A) = c • leftBond A :=
  Op.embed_smul _ _ _

theorem right_scale (c : ℂ) (A : Bond) : rightBond (c • A) = c • rightBond A :=
  Op.embed_smul _ _ _

theorem left_one : leftBond (1 : Bond) = 1 := Op.embed_one _

theorem right_one : rightBond (1 : Bond) = 1 := Op.embed_one _


theorem tb_braid (x y : ℂ) :
    Braid (combination (1 - 2 * (x - y)) (2 * (x - y) ^ 2 - (x - y)) (2 * (x - y)))
      (combination (1 - 2 * x) (2 * x ^ 2 - x) (2 * x))
      (combination (1 - 2 * y) (2 * y ^ 2 - y) (2 * y)) := by
  simp only [Braid, combination, left_add, right_add, left_scale, right_scale, left_one, right_one]
  apply columns
  intro i j k
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, leftP, rightP, leftE, rightE,
    leftE_same, rightE_same, leftE_cross, rightE_cross, leftE₁₃, rightE₁₃,
    leftP₁₂, leftP₁₃, leftP₂₃, rightP₁₂, rightP₁₃, rightP₂₃, form_symm]
  module

theorem tl_braid (x y : ℂ) :
    Braid (combination (1 - x + 2 * y - x * y) 0 (x - y))
      (combination (1 - x) 0 x) (combination (1 - y) 0 y) := by
  simp only [Braid, combination, zero_smul, add_zero, left_add, right_add, left_scale,
    right_scale, left_one, right_one]
  apply columns
  intro i j k
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, leftE, rightE, leftE_same, rightE_same, leftE_cross,
    rightE_cross]
  module

theorem rational_spectral : Spectral (rational X) := by
  intro u v
  refine ⟨rational (X * C u - X * C v), ?_, fun z => ?_⟩
  · simp [rational_eval, combination]
  · simpa [rational_eval, mul_comm u z, mul_comm v z] using tb_braid (z * u) (z * v)

theorem tl_spectral : Spectral tl := by
  intro u v
  refine ⟨tlExchange (X * C u) (X * C v), ?_, fun z => ?_⟩
  · simp [tlExchange, weights_eval, combination]
  · simpa [tlExchange, weights_eval, tl_eval, mul_comm u z, mul_comm v z] using tl_braid (z * u) (z * v)

theorem rational_normal : Normal (rational X) where
  commute := joint_of_braid _ rational_spectral
  adjoint m u v := by
    have e : (value (rational X) m v).conjTranspose =
        value (rational X) m (1 / 2 - star v) := by
      rw [value_eq, value_eq, rational_eval, rational_eval, eval_X, eval_X, star_transfer]
      congr 2 <;> simp <;> ring
    rw [e]
    exact joint_of_braid _ rational_spectral m u _

theorem tl_normal : Normal tl where
  commute := joint_of_braid _ tl_spectral
  adjoint m u v := by
    have e : (value tl m v).conjTranspose = value tl m (1 - star v) := by
      rw [value_eq, value_eq, tl_eval, tl_eval, star_transfer]
      simp
    rw [e]
    exact joint_of_braid _ tl_spectral m u _

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
