module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainProductRule
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainCrossing
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Ring

/-!
# Polynomial unitarity in the coefficient algebra

Check the identity at all complex parameter values. Polynomial
interpolation then proves the formal scalar property used by the
transport recursion.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Polynomial

theorem series_mul (A B : Gate) : series (A * B) = series A * series B := by
  apply PowerSeries.ext
  intro k
  rw [PowerSeries.coeff_mul]
  ext s t
  simp only [series, PowerSeries.coeff_mk, Matrix.map_apply, Matrix.mul_apply, Matrix.sum_apply,
    Polynomial.finsetSum_coeff, Polynomial.coeff_mul]
  exact Finset.sum_comm

theorem negative_coeff (p : Poly) (k : ℕ) :
    (p.comp (-X)).coeff k = (-1 : ℂ) ^ k * p.coeff k := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [add_comp, coeff_add, coeff_add, hp, hq, mul_add]
  | monomial n a =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp,
      show (-X : Poly) = C (-1) * X by simp, mul_pow, ← map_pow, ← mul_assoc, ← map_mul,
      coeff_C_mul, coeff_C_mul, coeff_X_pow]
    split
    · rename_i h
      subst n
      ring
    · simp

def reversed (P : Gate) : Gate :=
  fun s t => ((P t s).map (starRingEnd ℂ)).comp (-X)

theorem reversed_eval (P : Gate) (z : ℂ) :
    specialize (reversed P) z = (specialize P (-star z)).conjTranspose := by
  ext s t
  have h := Polynomial.eval_map_apply (p := P t s) (starRingEnd ℂ) (-star z)
  simpa [specialize, reversed, Polynomial.eval_comp] using h

theorem reversed_series (P : Gate) : series (reversed P) = reflect (series P) := by
  apply PowerSeries.ext
  intro n
  rw [reflect_coeff]
  ext s t
  simp only [series, PowerSeries.coeff_mk, Matrix.map_apply, reversed, negative_coeff,
    Polynomial.coeff_map, Matrix.smul_apply, Matrix.conjTranspose_apply, smul_eq_mul, starRingEnd_apply]

theorem scalar_criterion (A : Gate) (h : ∀ z, ∃ d : ℂ, specialize A z = d • (1 : Bond)) :
    ScalarSeries (series A) := by
  let i : Config 2 := fun _ => 0
  let p := A i i
  have eq (s t : Config 2) : A s t = p * C ((1 : Bond) s t) := by
    apply Polynomial.funext
    intro z
    obtain ⟨d,ed⟩ := h z
    change (specialize A z) s t = _
    rw [ed, Matrix.smul_apply, smul_eq_mul, eval_mul, eval_C]
    change _ = specialize A z i i * _
    rw [ed, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  intro k
  refine ⟨p.coeff k, ?_⟩
  ext s t
  rw [series, PowerSeries.coeff_mk, Matrix.map_apply, eq s t, coeff_mul_C,
    Matrix.smul_apply, smul_eq_mul]

theorem unit_of_eval (P : Gate)
    (h : ∀ z, ∃ d : ℂ, specialize P z * (specialize P (-star z)).conjTranspose = d • (1 : Bond)) :
    Unitary (series P) (series (dot P)) := by
  apply unit_of_product
  rw [← reversed_series, ← series_mul]
  apply scalar_criterion
  intro z
  have e : specialize (P * reversed P) z = specialize P z * specialize (reversed P) z :=
    Matrix.map_mul
  rw [e, reversed_eval]
  exact h z

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
