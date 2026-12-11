module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TensorRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.WindowRows

/-! The three-site coefficients of the periodic commutator with an operator of
range two. Vanishing of these leading coefficients suffices; the commutator
itself may have arbitrary terms of range two or less. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor
open PlanarInPlane XYZZeroField
open Chain (offset)

/-- Extract a three-site row of the commutator without assuming it vanishes. -/
public theorem leading_coefficient {N} (hN : 6 ≤ N) (p : Parameters) {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N 2)
    (s : Fin N) (v : PauliWord 3) (hl : v 0 ≠ .I) (hr : v 2 ≠ .I) :
    (placed s v).coeff ⁅hamiltonian .periodic p N, Q⁆ =
    ∑ a, ∑ b, (p.J a b : ℂ) * ((placed s v).response (placed s ![axis a, axis b]) Q +
      (placed s v).response (placed (offset s 1) ![axis a, axis b]) Q) :=
  extension_end_coefficient (n := 0) hN p rangeQ s v hl hr

/-- Component form of the Pauli cross-product matrix. -/
public theorem cross_entry (A B : Matrix (Fin 3) (Fin 3) ℂ) (i e j : Fin 3) :
    (A * crossTable (axis e) * B) i j = triple A B i e j := by
  fin_cases e <;> simp [crossTable, axis, triple, cross, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

/-- The full three-letter coefficient is the difference of the two neighboring
two-site corrections, also when a three-site source is present. -/
public theorem pair_coefficient {N} (hN : 6 ≤ N) (p : Parameters) {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N 2) (s : Fin N) (i e j : Fin 3) :
    (placed s (![axis i, axis e, axis j] : PauliWord 3)).coeff ⁅hamiltonian .periodic p N, Q⁆ =
      (2 * Complex.I) * (triple (couplings p) (endpointTable Q (offset s 1) []) i e j -
        triple (endpointTable Q s []) (couplings p) i e j) := by
  let v : PauliWord 3 := ![axis i, axis e, axis j]
  have eq := leading_coefficient hN p rangeQ s v (axis_ne_I i) (axis_ne_I j)
  have wordEq : placed s v = placedList s [axis i, axis e, axis j] := by
    rw [placedList_eq]
    apply congrArg (placed s)
    funext a
    fin_cases a <;> rfl
  rw [wordEq] at eq
  have combine (a b : Fin 3) := congrArg₂ (· + ·)
    (left_extension rangeQ s i j a b (axis e) [] rfl hN)
    (right_extension rangeQ s i j a b (axis e) [] rfl hN)
  simp only [List.nil_append, List.cons_append, List.length_nil, Nat.zero_add] at combine
  simp_rw [combine, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero] at eq
  have filterRow (a : Fin 3) (f : Fin 3 → ℂ) :
      (∑ b, if i = a then f b else 0) = if i = a then ∑ b, f b else 0 := by
    by_cases h : i = a <;> simp [h]
  simp only [filterRow, Finset.sum_ite_eq, Finset.mem_univ, ite_true] at eq
  change (placed s v).coeff _ = _
  rw [wordEq, ← cross_entry, ← cross_entry]
  simp only [couplings, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three] at eq ⊢
  linear_combination eq

/-- On every ring with at least six sites the leading equation couples just the
two adjacent coefficient tables. The start s can be the closing bond. -/
public theorem pair_equation {N} (hN : 6 ≤ N) (p : Parameters) {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N 2)
    (rangeC : ⁅hamiltonian .periodic p N, Q⁆ ∈ Chain.rangeLE (Fin 2) .periodic N 2)
    (s : Fin N) (i e j : Fin 3) :
    triple (endpointTable Q s []) (couplings p) i e j =
      triple (couplings p) (endpointTable Q (offset s 1) []) i e j := by
  let v : PauliWord 3 := ![axis i, axis e, axis j]
  have farWord : ¬ OpenWithin v 2 := by
    intro near
    have := near 0 2 (axis_ne_I i) (axis_ne_I j)
    omega
  have zero := coeff_placed_zero rangeC s v (by omega) farWord
  rw [show (placed s v).coeff _ = _ from pair_coefficient hN p rangeQ s i e j] at zero
  exact (sub_eq_zero.mp ((mul_eq_zero.mp zero).resolve_left (by norm_num))).symm

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
