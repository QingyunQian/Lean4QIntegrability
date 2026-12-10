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

private theorem far {N} (hN : 6 ≤ N) (s : Fin N) (w : PauliWord N)
    (left : w s ≠ .I) (right : w (offset s 2) ≠ .I) : ¬ w.Within 2 := by
  rintro (empty | ⟨j, inside⟩)
  · exact left (empty s)
  obtain ⟨a, ha, ea⟩ := inside s left
  obtain ⟨b, hb, eb⟩ := inside _ right
  rw [ea, offset_add] at eb
  have := (offset_injective j (by omega : a + 2 < N) (by omega : b < N)).mp eb
  omega

/-- Extract a three-site row of the commutator without assuming it vanishes. -/
public theorem leading_coefficient {N} (hN : 6 ≤ N) (p : Parameters) {Q : Op (Fin 2) (Fin N)}
    (rangeQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N 2)
    (s : Fin N) (v : PauliWord 3) (hl : v 0 ≠ .I) (hr : v 2 ≠ .I) :
    (placed s v).coeff ⁅hamiltonian .periodic p N, Q⁆ =
    ∑ a, ∑ b, (p.J a b : ℂ) * ((placed s v).response (placed s ![axis a, axis b]) Q +
      (placed s v).response (placed (offset s 1) ![axis a, axis b]) Q) := by
  classical
  let w := placed s v
  have left : w s ≠ .I := by
    have val : w s = v 0 := by simpa [w] using placed_at s v (by omega : 3 ≤ N) 0
    rwa [val]
  have right : w (offset s 2) ≠ .I := fun e => hr ((placed_at s v (by omega) (2 : Fin 3)).symm.trans e)
  have field (a : Fin 3) (d : Fin N) : w.response (placed d ![axis a]) Q = 0 := by
    rw [field_response]
    by_cases hz : (w d).phase (axis a) - (axis a).phase (w d) = 0
    · rw [hz, zero_mul]
    have keep (i : Fin N) (hi : w i ≠ .I) : w.combine (placed d ![axis a]) i ≠ .I := by
      change (w i).combine (placed d ![axis a] i) ≠ .I
      rw [one_site_letters]
      split
      · rename_i e; subst i; exact field_input_nonidentity _ _ hz
      · cases h : w i <;> simp_all [Pauli.combine]
    rw [PauliWord.coeff_eq_zero_of_not_within rangeQ _ (far hN s _ (keep _ left) (keep _ right)), mul_zero]
  have bonds (a b : Fin 3) : (∑ j : Fin N, w.response (placed j ![axis a, axis b]) Q) =
      w.response (placed s ![axis a, axis b]) Q + w.response (placed (offset s 1) ![axis a, axis b]) Q := by
    have ne : s ≠ offset s 1 := by
      simpa using (offset_injective s (by omega : 0 < N) (by omega : 1 < N)).not.mpr (by decide : 0 ≠ 1)
    rw [← Finset.sum_subset (Finset.subset_univ ({s, offset s 1} : Finset _))]
    · simp [ne]
    · intro j _ hj
      let d := j - s
      have atj : offset s d.val = j := offset_relative s j
      have big : 2 ≤ d.val := by
        by_contra! h
        have cases : d.val = 0 ∨ d.val = 1 := by omega
        rcases cases with a | b <;> simp [← atj, *, Finset.mem_insert, Finset.mem_singleton] at hj
      rw [← atj]
      exact exterior_bond_zero (n := 1) hN s v hl hr d big _ _ (axis_ne_I _) (axis_ne_I _)
        (Chain.rangeLE_mono (by decide : 2 ≤ 3) rangeQ)
  have allRows : w.coeff ⁅hamiltonian .periodic p N, Q⁆ =
      (∑ a, ∑ b, (p.J a b : ℂ) * ∑ j : Fin N, w.response (placed j ![axis a, axis b]) Q) +
      (∑ a, (p.b a : ℂ) * ∑ j : Fin N, w.response (placed j ![axis a]) Q) := by
    simp only [Ring.lie_def, hamiltonian, dite_eq_left (by omega : 2 ≤ N), bondDensity_eq,
    translationSum_exchange, couplings, Matrix.map_apply, XXZAxialField.site_eq_placed,
    add_mul, mul_add, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    PauliWord.coeff_sub, PauliWord.coeff_sum, PauliWord.coeff_add, PauliWord.coeff_smul]
    simp only [← PauliWord.response_eq, PauliWord.coeff_sub, Finset.sum_sub_distrib,
      mul_sub, sub_add_sub_comm]
  simpa only [bonds, field, Finset.sum_const_zero, mul_zero, add_zero] using allRows

private theorem cross_entry (A B : Matrix (Fin 3) (Fin 3) ℂ) (i e j : Fin 3) :
    (A * crossTable (axis e) * B) i j = triple A B i e j := by
  fin_cases e <;> simp [crossTable, axis, triple, cross, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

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
  have eq := (leading_coefficient hN p rangeQ s v (axis_ne_I i) (axis_ne_I j)).symm.trans
    (coeff_placed_zero rangeC s v (by omega) farWord)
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
  rw [← cross_entry, ← cross_entry]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)
  simp only [couplings, Matrix.mul_apply, Matrix.map_apply, Fin.sum_univ_three] at eq ⊢
  linear_combination -eq

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
