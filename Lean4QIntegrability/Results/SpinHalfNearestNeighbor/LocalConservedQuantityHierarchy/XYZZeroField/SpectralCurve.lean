module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.EightVertex
public import Mathlib.RingTheory.PowerSeries.Binomial
public import Mathlib.RingTheory.PowerSeries.Inverse
public import Mathlib.RingTheory.PowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.PowerSeries.Substitution
public import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.LinearCombination

/-! A formal branch of the Baxter curve at its swap vertex. The construction
uses the unique square-root series with constant coefficient one and allows
arbitrary signs for the real physical couplings. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open PowerSeries
noncomputable section

def radicandTail (g z : ℂ) : PowerSeries ℂ :=
  (C (z ^ 2 - 1 - g ^ 2) + C (g ^ 2) * X ^ 2) * X ^ 2

private theorem radicand_zero (g z : ℂ) : constantCoeff (radicandTail g z) = 0 := by
  simp [radicandTail]

def squareRoot (g z : ℂ) : PowerSeries ℂ :=
  (binomialSeries ℂ (1 / 2 : ℚ)).subst (radicandTail g z)

private theorem squareRoot_squared (g z : ℂ) :
    squareRoot g z ^ 2 = 1 + radicandTail g z := by
  let v := radicandTail g z
  have sub : HasSubst v := HasSubst.of_constantCoeff_zero' (radicand_zero g z)
  have bin : (binomialSeries ℂ (1 / 2 : ℚ)) ^ 2 = 1 + (X : PowerSeries ℂ) := by
    rw [sq, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num,
      show (1 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat, pow_one]
  change ((binomialSeries ℂ (1 / 2 : ℚ)).subst v) ^ 2 = 1 + v
  rw [← subst_pow sub, bin, subst_add sub, ← coe_substAlgHom sub, map_one, substAlgHom_X sub]

private theorem squareRoot_zero (g z : ℂ) : constantCoeff (squareRoot g z) = 1 := by
  rw [squareRoot, constantCoeff_eq, constantCoeff_subst_of_constantCoeff_zero (radicand_zero g z)]
  simp

def denominator (g : ℂ) : PowerSeries ℂ := 1 - C (g ^ 2) * X ^ 2

/-- Parallel eight-vertex weight when the straight weight is the formal parameter X. -/
def parallelSeries (g z : ℂ) : PowerSeries ℂ :=
  (C z * X + squareRoot g z) * (denominator g)⁻¹

theorem parallelSeries_zero (g z : ℂ) : constantCoeff (parallelSeries g z) = 1 := by
  simp [parallelSeries, denominator, squareRoot_zero, PowerSeries.constantCoeff_inv]

theorem spectral_onCurve (g z : ℂ) :
    OnCurve (C g) (C z) (parallelSeries g z) X := by
  let A := parallelSeries g z
  let D := denominator g
  have unit : D ≠ 0 := fun h => by
    have := congrArg constantCoeff h
    simp [D, denominator] at this
  have cancel : D⁻¹ * D = 1 := PowerSeries.inv_mul_cancel _ (by simp [D, denominator])
  have eq : A * D = C z * X + squareRoot g z := by
    change ((_ * D⁻¹) * D) = _
    rw [mul_assoc, cancel, mul_one]
  have sqr := squareRoot_squared g z
  change A ^ 2 + X ^ 2 - 1 - C g ^ 2 * A ^ 2 * X ^ 2 = 2 * C z * A * X
  apply mul_right_cancel₀ unit
  have expansion : (A * D - C z * X) ^ 2 = 1 + radicandTail g z := by
    simpa [eq] using sqr
  dsimp [D, denominator, radicandTail] at expansion ⊢
  simp only [map_sub, map_pow, map_one] at expansion ⊢
  linear_combination expansion

/-- The tangent is the axial weight of the XYZ Hamiltonian. -/
theorem parallelSeries_one (g z : ℂ) : coeff 1 (parallelSeries g z) = z := by
  have eq := congrArg (coeff 1) (spectral_onCurve g z)
  have slope : coeff 1 (parallelSeries g z) + coeff 1 (parallelSeries g z) =
      constantCoeff (2 : PowerSeries ℂ) * z := by
    simpa [sq, coeff_one_mul, coeff_zero_eq_constantCoeff_apply, parallelSeries_zero] using eq
  rw [show (2 : PowerSeries ℂ) = 1 + 1 by norm_num, map_add, map_one] at slope
  linear_combination slope / 2

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
