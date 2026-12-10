module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.TopRecursion
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TensorRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.PhysicalConverse
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.BondRows

/-! Classify the highest coefficients of every finite-ring candidate whose
commutator stays within its own locality range. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor PlanarInPlane XYZZeroField

/-- For range n+2 the same scalar describes the full highest-range tensor
at every start. Both the field and the lower-range coefficients are arbitrary. -/
public theorem physical_top_tables {N n : ℕ} (size : 2 * (n + 3) ≤ N) {p : Parameters}
    (hp : rankTwoDifferentKernels p ∨ p.J.det ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2))
    (comm : ⁅hamiltonian .periodic p N, Q⁆ ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2)) :
    ∃ c : ℂ, ∀ s m, m.length = n →
      endpointTable Q s m = c • orderedTopProduct (couplings p) m := by
  apply eq_smul_orderedTopProduct (by omega) hp n
  cases n with
  | zero =>
    intro s x
    have entry (e : Fin 3) :
        endpointTable Q s [] * crossTable (axis e) * couplings p =
          couplings p * crossTable (axis e) * endpointTable Q (Chain.offset s 1) [] := by
      ext i j
      rw [cross_entry, cross_entry]
      exact pair_equation size p rangeQ comm s i e j
    cases x with
    | I => simp [crossTable]
    | X => exact entry 0
    | Y => exact entry 1
    | Z => exact entry 2
  | succ n =>
    intro s m len x y
    exact (extension_rows_of_bounded_commutator size p rangeQ comm s x y m len).symm

/-- The ordered-product description characterizes the highest-range solutions.
The same scalar must work for all words and every marked start of the ring. -/
public theorem bounded_commutator_iff_top_tables {N n : ℕ} (size : 2 * (n + 3) ≤ N)
    {p : Parameters} (hp : rankTwoDifferentKernels p ∨ p.J.det ≠ 0) {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2)) :
    ⁅hamiltonian .periodic p N, Q⁆ ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2) ↔
      ∃ c : ℂ, ∀ s m, m.length = n →
        endpointTable Q s m = c • orderedTopProduct (couplings p) m :=
  ⟨physical_top_tables size hp rangeQ, fun ⟨c, tables⟩ =>
    physical_top_converse size p rangeQ c tables⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
