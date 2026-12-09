module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Density
public import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Coefficients
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-! Pauli coefficients that bound the ranges from below, for a general exchange matrix.

On a ring of at least three sites the exchange part `∑_j h(A)_j` contains `σ^α_0 σ^β_1` with
coefficient `A_{αβ}` (`coeff_exchange`), so it does not have range one unless `A = 0`. On a ring
of at least four sites the charge `i ∑_j [h_j, h_{j+1}]` contains `σ^a_0 σ^e_1 σ^d_2` with
coefficient `-2 T_{aed}` (`coeff_charge`), and three distinct sites do not fit into two.

For a symmetric exchange matrix `T_{0e1}` is component `e` of the cross product of rows `0` and
`1`, and `det J` is the scalar product of row `2` with it. A symmetric exchange matrix of rank
three therefore has `T_{0e1} ≠ 0` for some `e` (`exists_triple_ne_zero`). In principal axes
this is `T_{021} = J_x J_y`, the coefficient `-2 J_x J_y` of `X_0 Z_1 Y_2`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis rank_three_iff_det_ne_zero
  rank_pos_iff_entry)
open Results.XXZ.NoHigherLocalCharges.ZeroField (coeff_sum_placed_self coeff_sum_placed_ne
  placed_not_within_two)

/-! ### Strings of axis letters -/

/-- The coefficient of a string at the first site in the sum of all translates of a string
without identity factors, on a ring longer than the string. -/
theorem coeff_sum_placed {m N : ℕ} (pos : 0 < m) (hN : m < N) {first : Fin N}
    (zero : first.val = 0) (u : PauliWord m) {v : PauliWord m} (full : ∀ d, v d ≠ .I) :
    (placed first u).coeff (∑ j : Fin N, (placed j v).matrix) = if u = v then 1 else 0 := by
  split_ifs with e
  · subst e
    exact coeff_sum_placed_self pos hN zero full
  · exact coeff_sum_placed_ne pos hN zero full e

theorem pair_full (α β : Fin 3) (i : Fin 2) : (![axis α, axis β] : PauliWord 2) i ≠ .I := by
  fin_cases i <;> exact axis_ne_I _

theorem pair_eq_iff (α β α' β' : Fin 3) :
    (![axis α, axis β] : PauliWord 2) = ![axis α', axis β'] ↔ α = α' ∧ β = β' := by
  constructor
  · intro e
    exact ⟨axis_injective (congrFun e 0), axis_injective (congrFun e 1)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

theorem triple_full (a e d : Fin 3) (i : Fin 3) :
    (![axis a, axis e, axis d] : PauliWord 3) i ≠ .I := by
  fin_cases i <;> exact axis_ne_I _

theorem triple_eq_iff (a e d a' e' d' : Fin 3) :
    (![axis a, axis e, axis d] : PauliWord 3) = ![axis a', axis e', axis d'] ↔
      a = a' ∧ e = e' ∧ d = d' := by
  constructor
  · intro h
    exact ⟨axis_injective (congrFun h 0), axis_injective (congrFun h 1),
      axis_injective (congrFun h 2)⟩
  · rintro ⟨rfl, rfl, rfl⟩
    rfl

/-! ### The two coefficients -/

/-- The exchange part on a ring of at least three sites contains `σ^α_0 σ^β_1` with
coefficient `A_{αβ}`. -/
theorem coeff_exchange {N : ℕ} (hN : 3 ≤ N) (A : Matrix (Fin 3) (Fin 3) ℂ) {first : Fin N}
    (zero : first.val = 0) (α β : Fin 3) :
    (placed first ![axis α, axis β]).coeff
      (Chain.translationSum .periodic (show 2 ≤ N by omega) (exchange A)) = A α β := by
  simp only [translationSum_exchange, PauliWord.coeff_sum, PauliWord.coeff_smul,
    coeff_sum_placed (by decide) (show 2 < N by omega) zero _ (pair_full _ _), pair_eq_iff]
  rw [Finset.sum_eq_single α, Finset.sum_eq_single β]
  · simp
  · intro β' _ ne
    simp [ne.symm]
  · simp
  · intro α' _ ne
    simp [ne.symm]
  · simp

/-- The charge on a ring of at least four sites contains `σ^a_0 σ^e_1 σ^d_2` with coefficient
`-2 T_{aed}`. -/
theorem coeff_charge {N : ℕ} (hN : 4 ≤ N) (A : Matrix (Fin 3) (Fin 3) ℂ) {first : Fin N}
    (zero : first.val = 0) (a e d : Fin 3) :
    (placed first ![axis a, axis e, axis d]).coeff
      (Chain.translationSum .periodic (show 3 ≤ N by omega) (chargeDensity A)) =
        -2 * triple A A a e d := by
  simp only [translationSum_chargeDensity_eq, PauliWord.coeff_sum, PauliWord.coeff_smul,
    coeff_sum_placed (by decide) (show 3 < N by omega) zero _ (triple_full _ _ _), triple_eq_iff]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single e, Finset.sum_eq_single d]
  · simp
  · intro d' _ ne
    simp [ne.symm]
  · simp
  · intro e' _ ne
    simp [ne.symm]
  · simp
  · intro a' _ ne
    simp [ne.symm]
  · simp

/-! ### The two lower bounds -/

/-- A nonzero exchange on a ring of at least three sites does not have range one. -/
theorem exchange_not_mem_range_one {A : Matrix (Fin 3) (Fin 3) ℂ} {α β : Fin 3}
    (ne : A α β ≠ 0) {N : ℕ} (hN : 3 ≤ N) :
    Chain.translationSum .periodic (show 2 ≤ N by omega) (exchange A) ∉
      Chain.rangeLE (Fin 2) .periodic N 1 := by
  intro mem
  let first : Fin N := ⟨0, by omega⟩
  have apart : ¬ OpenWithin (![axis α, axis β] : PauliWord 2) 1 := fun h =>
    absurd (h 0 1 (pair_full α β 0) (pair_full α β 1)) (by decide)
  have zero := coeff_placed_zero mem first ![axis α, axis β] (by omega) apart
  rw [coeff_exchange hN A rfl] at zero
  exact ne zero

/-- The charge of range three on a ring of at least four sites does not have range two, as
soon as one of the coefficients `T_{aed}` is nonzero. -/
theorem charge_not_mem_range_two {A : Matrix (Fin 3) (Fin 3) ℂ} {a e d : Fin 3}
    (ne : triple A A a e d ≠ 0) {N : ℕ} (hN : 4 ≤ N) :
    Chain.translationSum .periodic (show 3 ≤ N by omega) (chargeDensity A) ∉
      Chain.rangeLE (Fin 2) .periodic N 2 := by
  intro mem
  let first : Fin N := ⟨0, by omega⟩
  have zero := PauliWord.coeff_eq_zero_of_not_within mem (placed first ![axis a, axis e, axis d])
    (placed_not_within_two (by omega) first (triple_full a e d))
  rw [coeff_charge hN A rfl] at zero
  exact ne (by simpa using zero)

/-! ### Nonzero coefficients from the rank -/

theorem couplings_isSymm {p : Parameters} (symm : p.J.IsSymm) : (couplings p).IsSymm :=
  symm.map _

/-- An exchange matrix of rank three has a nonzero entry. -/
theorem exists_couplings_ne_zero {p : Parameters} (rank : p.J.rank = 3) :
    ∃ α β, couplings p α β ≠ 0 := by
  obtain ⟨α, β, ne⟩ := rank_pos_iff_entry.mp (show 0 < p.J.rank by omega)
  exact ⟨α, β, Complex.ofReal_ne_zero.mpr ne⟩

/-- For a symmetric exchange matrix, `det J = ∑_e J_{2e} T_{0e1}`. At rank three one of the
strings `X σ^e Y` therefore has a nonzero coefficient in `[h₁₂, h₂₃]`. -/
theorem exists_triple_ne_zero {p : Parameters} (symm : p.J.IsSymm) (rank : p.J.rank = 3) :
    ∃ e, triple (couplings p) (couplings p) 0 e 1 ≠ 0 := by
  by_contra! none
  apply rank_three_iff_det_ne_zero.mp rank
  have h₀ := none 0
  have h₁ := none 1
  have h₂ := none 2
  have s₁₀ : p.J 1 0 = p.J 0 1 := symm.apply 0 1
  have s₂₀ : p.J 2 0 = p.J 0 2 := symm.apply 0 2
  have s₂₁ : p.J 2 1 = p.J 1 2 := symm.apply 1 2
  simp only [triple, cross, couplings, Matrix.map_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, s₂₁] at h₀ h₁ h₂
  norm_cast at h₀ h₁ h₂
  rw [Matrix.det_fin_three, s₁₀, s₂₀, s₂₁]
  linear_combination p.J 0 2 * h₀ + p.J 1 2 * h₁ + p.J 2 2 * h₂

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField
