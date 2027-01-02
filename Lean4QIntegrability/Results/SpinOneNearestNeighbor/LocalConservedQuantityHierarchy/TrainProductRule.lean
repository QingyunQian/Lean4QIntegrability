module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainParity
import Mathlib.Tactic.Ring

/-!
# Differentiating formal unitarity

The formal derivative obeys the ordered product rule on the
noncommutative algebra of operator coefficients. Reflection
anticommutes with differentiation.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open PowerSeries

variable {m : ℕ}

def diff (A : Series m) : Series m := PowerSeries.mk fun k => (k + 1) • coeff (k + 1) A

theorem diff_coeff (A : Series m) (k : ℕ) :
    coeff k (diff A) = (k + 1) • coeff (k + 1) A := coeff_mk _ _

theorem diff_mul (A B : Series m) : diff (A * B) = diff A * B + A * diff B := by
  apply PowerSeries.ext
  intro k
  rw [diff_coeff, coeff_mul, Finset.smul_sum, map_add, coeff_mul, coeff_mul]
  let term (p : ℕ × ℕ) := coeff p.1 A * coeff p.2 B
  have split : (∑ p ∈ Finset.antidiagonal (k + 1), (k + 1) • term p) =
      (∑ p ∈ Finset.antidiagonal (k + 1), p.1 • term p) +
      ∑ p ∈ Finset.antidiagonal (k + 1), p.2 • term p := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro p hp
    rw [← add_smul, Finset.mem_antidiagonal.mp hp]
  rw [split, Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ']
  simp only [term, diff_coeff, zero_smul, zero_add, smul_mul_assoc, mul_smul_comm]

theorem diff_reflect (A : Series m) : diff (reflect A) = -reflect (diff A) := by
  apply PowerSeries.ext
  intro k
  rw [diff_coeff, reflect_coeff, map_neg, reflect_coeff, diff_coeff]
  have h := ((Nat.cast_commute k (coeff (k + 1) A).conjTranspose).add_left
    (Commute.one_left _)).eq
  simpa [pow_succ, smul_comm (k + 1 : ℕ)] using h

theorem ScalarSeries.diff {A : Series m} (s : ScalarSeries A) :
    ScalarSeries (Train.diff A) := by
  intro k
  obtain ⟨z,e⟩ := s (k + 1)
  exact ⟨(k + 1) • z, by rw [diff_coeff, e, smul_assoc]⟩

theorem diff_series (P : Gate) : diff (series P) = series (dot P) := by
  apply PowerSeries.ext
  intro k
  rw [diff_coeff]
  ext s t
  simp [series, dot, Polynomial.coeff_derivative, ← Nat.cast_smul_eq_nsmul ℂ, mul_comm]

theorem unit_of_product {P : Gate} (s : ScalarSeries (series P * reflect (series P))) :
    Unitary (series P) (series (dot P)) := by
  refine ⟨s, ?_⟩
  have d := s.diff
  rwa [diff_mul, diff_reflect, diff_series, mul_neg, ← sub_eq_add_neg] at d

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
