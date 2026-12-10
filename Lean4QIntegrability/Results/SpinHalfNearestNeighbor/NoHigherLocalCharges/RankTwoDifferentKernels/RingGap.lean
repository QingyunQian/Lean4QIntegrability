module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Gap
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.FieldGap
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.CorrectionGap
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.WindowCoefficient
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field

/-! On a periodic chain, neither a uniform field nor an arbitrary two-local correction
can cancel the gap in the commutator of the Hamiltonian with the exchange boost. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor XYZZeroField
open ReshetikhinCondition (leftBond rightBond)
open Results.XXZ.NoHigherLocalCharges.ZeroField (lie_translationSum_lie_bonds)

attribute [local instance] LieRing.ofAssociativeRing

/-- The oriented sum of commutators of adjacent exchange bonds. -/
@[expose] public noncomputable def exchangeBoost (p : Parameters) {N : ℕ} (size : 3 ≤ N) :
    Op (Fin 2) (Fin N) :=
  Chain.translationSum .periodic size ⁅leftBond (bondDensity p), rightBond (bondDensity p)⁆

/-- Exact ring coefficient at every start and every pair of endpoint letters. -/
public theorem corrected_boost_gap {N : ℕ} (size : 6 ≤ N) (p : Parameters) (c : ℂ)
    {Y : Op (Fin 2) (Fin N)} (low : Y ∈ Chain.rangeLE (Fin 2) .periodic N 2)
    (s : Fin N) (i j : Fin 3) :
    (placed s (gap i j)).coeff ⁅hamiltonian .periodic p N, c • exchangeBoost p (by omega) + Y⁆ =
      c * (gap i j).coeff ⁅leftBond (bondDensity p) + rightBond (bondDensity p),
        ⁅leftBond (bondDensity p), rightBond (bondDensity p)⁆⁆ := by
  rw [lie_add, PauliWord.coeff_add, correction_gap_zero size p low, add_zero,
    lie_smul, PauliWord.coeff_smul, XXZAxialField.hamiltonian_eq p (by omega), add_lie,
    PauliWord.coeff_add, exchangeBoost, bondDensity_eq, field_boost_gap size, add_zero,
    lie_translationSum_lie_bonds (by omega)]
  exact congrArg (c * ·) (coeff_translationSum_window (m := 2) size s _ (axis_ne_I i) (axis_ne_I j) _)

/-- The cofactor obstruction detects the boost even after an arbitrary two-local correction. -/
public theorem scalar_zero_of_cofactor {N : ℕ} (size : 6 ≤ N) {p : Parameters}
    (obstruction : ¬ Commute p.J p.J.adjugate.transpose) {c : ℂ} {Y : Op (Fin 2) (Fin N)}
    (low : Y ∈ Chain.rangeLE (Fin 2) .periodic N 2)
    (comm : ⁅hamiltonian .periodic p N, c • exchangeBoost p (by omega) + Y⁆ ∈
      Chain.rangeLE (Fin 2) .periodic N 2) : c = 0 := by
  obtain ⟨i, j, nonzero⟩ := exists_gap_of_cofactor obstruction
  let s : Fin N := ⟨0, by omega⟩
  have far : ¬ OpenWithin (gap i j) 2 := by
    intro near
    have := near 0 2 (axis_ne_I i) (axis_ne_I j)
    omega
  have zero := coeff_placed_zero comm s (gap i j) (by omega) far
  rw [corrected_boost_gap size p c low, bondDensity_eq] at zero
  exact (mul_eq_zero.mp zero).resolve_right nonzero

/-- At rank two with distinct null lines only a zero boost multiple can have
commutator of range at most two after any two-local correction. -/
public theorem scalar_zero_of_boost_commutator {N : ℕ} (size : 6 ≤ N) {p : Parameters}
    (hp : rankTwoDifferentKernels p) {c : ℂ} {Y : Op (Fin 2) (Fin N)}
    (low : Y ∈ Chain.rangeLE (Fin 2) .periodic N 2)
    (comm : ⁅hamiltonian .periodic p N, c • exchangeBoost p (by omega) + Y⁆ ∈
      Chain.rangeLE (Fin 2) .periodic N 2) : c = 0 := by
  exact scalar_zero_of_cofactor size (not_commute_cofactor hp) low comm

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
