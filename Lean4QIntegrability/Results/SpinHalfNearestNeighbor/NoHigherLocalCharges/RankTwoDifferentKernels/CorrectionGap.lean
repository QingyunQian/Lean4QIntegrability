module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Gap
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.BondRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TensorRows

/-! A two-local correction, even one that varies around the ring, cannot create a
three-site commutator coefficient with the identity between its endpoints. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor PlanarInPlane XYZZeroField
open Chain (offset)

/-- The three-site row with an empty middle vanishes for the commutator
of the full Hamiltonian with every operator supported in range two. -/
public theorem correction_gap_zero {N} (hN : 6 ≤ N) (p : Parameters) {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N 2) (s : Fin N) (i j : Fin 3) :
    (placed s (gap i j)).coeff ⁅hamiltonian .periodic p N, Q⁆ = 0 := by
  rw [leading_coefficient hN p rangeQ s _ (axis_ne_I i) (axis_ne_I j)]
  have wordEq : placed s (gap i j) = placedList s [axis i, .I, axis j] := by
    rw [placedList_eq]
    apply congrArg (placed s)
    funext a
    fin_cases a <;> rfl
  rw [wordEq]
  apply Finset.sum_eq_zero
  intro a _
  apply Finset.sum_eq_zero
  intro b _
  have l := left_extension rangeQ s i j a b .I [] rfl hN
  have r := right_extension rangeQ s i j a b .I [] rfl hN
  simp [crossTable] at l r
  simp [l, r]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
