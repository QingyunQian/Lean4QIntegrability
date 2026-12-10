module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.RingGap
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TensorRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.WindowCoefficient
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.BondRows
import Lean4QIntegrability.Knowledge.Pauli.RangeReduction

/-! Recover the strict three-site part of a candidate from its endpoint tables. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor XYZZeroField PlanarInPlane
open ReshetikhinCondition (leftBond rightBond)
open Results.XXZ.NoHigherLocalCharges.ZeroField (word)

private theorem endpoint_coeff {N : ℕ} (Q : Op (Fin 2) (Fin N)) (s : Fin N)
    (i j : Fin 3) (x : Pauli) :
    endpointTable Q s [x] i j = (placed s (![axis i,x,axis j] : PauliWord 3)).coeff Q := by
  unfold endpointTable listCoeff
  rw [placedList_eq]
  congr 2
  funext k
  fin_cases k <;> rfl

private theorem boost_table {N : ℕ} (size : 6 ≤ N) (p : Parameters) (s : Fin N)
    (x : Pauli) (i j : Fin 3) :
    endpointTable (exchangeBoost p (by omega)) s [x] i j =
      (2 * Complex.I) * (couplings p * crossTable x * couplings p) i j := by
  rw [endpoint_coeff, exchangeBoost, coeff_translationSum_window (m := 2) size s _
    (axis_ne_I i) (axis_ne_I j), bondDensity_eq, bond_commutator]
  simp only [PauliWord.coeff_smul, PauliWord.coeff_sum, word, PauliWord.coeff_matrix]
  congr 1
  have matchWord (a e d : Fin 3) :
      (![axis i, x, axis j] : PauliWord 3) = ![axis a, axis e, axis d] ↔
      i = a ∧ x = axis e ∧ j = d := by
    constructor
    · intro eq
      exact ⟨axis_injective (congrFun eq 0), congrFun eq 1, axis_injective (congrFun eq 2)⟩
    · rintro ⟨rfl, rfl, rfl⟩
      rfl
  simp only [matchWord, mul_ite, mul_one, mul_zero, ite_and]
  fin_cases i <;> fin_cases j <;> cases x <;> simp [Fin.sum_univ_three, axis, crossTable, Matrix.mul_apply, triple, cross] <;> ring

/-- A common three-site table multiple leaves only a two-local correction
after the corresponding exchange boost is subtracted. -/
public theorem residual_two_of_tables {N : ℕ} (size : 6 ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (localQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N 3)
    {c : ℂ} (tables : ∀ s x, endpointTable Q s [x] =
      c • (couplings p * crossTable x * couplings p)) :
    Q - (c / (2 * Complex.I)) • exchangeBoost p (by omega) ∈ Chain.rangeLE (Fin 2) .periodic N 2 := by
  apply reduce_of_top_zero (by omega) (Submodule.sub_mem _ localQ
    (Submodule.smul_mem _ _ (Chain.translationSum_mem_rangeLE _ le_rfl _)))
  intro s v left right
  have label {x : Pauli} (h : x ≠ .I) : ∃ a : Fin 3, x = axis a := by
    cases x
    · exact (h rfl).elim
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨i, hi⟩ := label left
  obtain ⟨j, hj⟩ := label right
  have form : v = ![axis i, v 1, axis j] := by
    funext k
    fin_cases k
    · exact hi
    · rfl
    · exact hj
  rw [form, PauliWord.coeff_sub, PauliWord.coeff_smul, ← endpoint_coeff, ← endpoint_coeff,
    tables, show endpointTable (Chain.translationSum .periodic _ _) s [v 1] i j = _ from boost_table size p s (v 1) i j]
  simp only [Matrix.smul_apply, smul_eq_mul]
  field_simp
  ring

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
