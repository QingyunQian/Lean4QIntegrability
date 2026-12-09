module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Density
import Mathlib.Tactic.Module

/-! The uniform field of the spin-1/2 ring, and the isotropic exchange that commutes with it.

The Hamiltonian of a ring of at least two sites is the exchange part plus the field
`F_N = ∑_α b_α ∑_j σ^α_j` (`hamiltonian_eq_exchange_add_field`). The field is a sum of on-site
terms and has range one (`field_mem_rangeLE_one`), for every direction and strength.

For a scalar exchange matrix `J = c · 1` the bond density is `c (X ⊗ X + Y ⊗ Y + Z ⊗ Z)`
(`exchange_scalar`). It commutes with `σ^α ⊗ 1 + 1 ⊗ σ^α` for each of the three axes
(`commute_pair_heisenberg`), so the charge `i ∑_j [h_j, h_{j+1}]` commutes with each component
of the total spin and hence with the field in any direction (`commute_field_charge`). No axis
is chosen along the field.

The charge contains `X_j Z_{j+1} Y_{j+2}` with coefficient `-2 T_{021} = -2 c²`
(`triple_scalar`). -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX

open ReshetikhinCondition (leftBond rightBond)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis hamiltonian)
open XYZZeroField

/-! ### The field -/

/-- The uniform field `∑_α b_α ∑_j σ^α_j` on `N` sites. -/
noncomputable def field (p : Parameters) (N : ℕ) : Op (Fin 2) (Fin N) :=
  ∑ α, (p.b α : ℂ) • ∑ j : Fin N, Op.site (axis α).matrix j

/-- The Hamiltonian of a ring of at least two sites is the sum of the exchange density over
its bonds, plus the field. -/
theorem hamiltonian_eq_exchange_add_field (p : Parameters) {N : ℕ} (h₂ : 2 ≤ N) :
    hamiltonian .periodic p N =
      Chain.translationSum .periodic h₂ (exchange (couplings p)) + field p N := by
  rw [hamiltonian, dite_eq_left h₂, bondDensity_eq, field]

/-- The field has range one. -/
theorem field_mem_rangeLE_one (bc : Boundary) (p : Parameters) (N : ℕ) :
    field p N ∈ Chain.rangeLE (Fin 2) bc N 1 :=
  Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
    site_mem_rangeLE_one bc _ j)

/-! ### Pauli strings on two sites -/

theorem site_zero (a : Pauli) : Op.site a.matrix (0 : Fin 2) = PauliWord.matrix ![a, .I] := by
  apply congrArg Op.tensor
  funext i
  fin_cases i <;> simp [Pauli.matrix]

theorem site_one (a : Pauli) : Op.site a.matrix (1 : Fin 2) = PauliWord.matrix ![.I, a] := by
  apply congrArg Op.tensor
  funext i
  fin_cases i <;> simp [Pauli.matrix]

theorem pair_mul (a b a' b' : Pauli) :
    PauliWord.matrix ![a, b] * PauliWord.matrix ![a', b'] =
      (a.phase a' * b.phase b') • PauliWord.matrix ![a.combine a', b.combine b'] := by
  have combined : PauliWord.combine ![a, b] ![a', b'] = ![a.combine a', b.combine b'] := by
    funext i
    fin_cases i <;> rfl
  have phases : PauliWord.phase ![a, b] ![a', b'] = a.phase a' * b.phase b' := by
    simp [PauliWord.phase, Fin.prod_univ_two]
  rw [PauliWord.matrix_mul, combined, phases]

/-! ### The isotropic exchange -/

/-- `X ⊗ X + Y ⊗ Y + Z ⊗ Z` commutes with `σ ⊗ 1 + 1 ⊗ σ` for every Pauli matrix `σ`. -/
theorem commute_pair_heisenberg (a : Pauli) :
    Commute (PauliWord.matrix ![a, .I] + PauliWord.matrix ![.I, a])
      (PauliWord.matrix ![Pauli.X, .X] + PauliWord.matrix ![Pauli.Y, .Y]
        + PauliWord.matrix ![Pauli.Z, .Z]) := by
  rw [commute_iff_eq]
  cases a <;> simp only [mul_add, add_mul, pair_mul, Pauli.phase, Pauli.combine] <;> module

/-- A scalar exchange matrix gives the density `c (X ⊗ X + Y ⊗ Y + Z ⊗ Z)`. -/
theorem exchange_scalar (c : ℂ) :
    exchange (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) =
      c • (PauliWord.matrix ![Pauli.X, .X] + PauliWord.matrix ![Pauli.Y, .Y]
        + PauliWord.matrix ![Pauli.Z, .Z]) := by
  simp [exchange, Fin.sum_univ_three, axis_zero, axis_one, axis_two, Matrix.one_apply, smul_add]

/-- The isotropic bond density commutes with each component of the spin of its two sites. -/
theorem commute_siteSum_exchange_scalar (c : ℂ) (a : Pauli) :
    Commute (∑ i : Fin 2, Op.site a.matrix i)
      (exchange (c • (1 : Matrix (Fin 3) (Fin 3) ℂ))) := by
  rw [Fin.sum_univ_two, site_zero, site_one, exchange_scalar]
  exact (commute_pair_heisenberg a).smul_right c

/-- A real scalar exchange matrix, with complex entries. -/
theorem couplings_scalar {p : Parameters} {a : ℝ}
    (scalar : p.J = a • (1 : Matrix (Fin 3) (Fin 3) ℝ)) :
    couplings p = (a : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
  ext i j
  by_cases h : i = j <;> simp [couplings, scalar, h]

/-- For a scalar exchange matrix the charge `i ∑_j [h_j, h_{j+1}]` commutes with the uniform
field in any direction, on every ring of at least three sites. -/
theorem commute_field_charge {p : Parameters} {c : ℂ}
    (scalar : couplings p = c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) {N : ℕ} (h₃ : 3 ≤ N) :
    Commute (field p N) (Chain.translationSum .periodic h₃ (chargeDensity (couplings p))) := by
  rw [translationSum_chargeDensity, scalar]
  exact (Commute.sum_left _ _ _ fun α _ => (commute_siteSum_translationSum_lie h₃ _
    (commute_siteSum_exchange_scalar c (axis α))).smul_left _).smul_right _

/-- For the exchange matrix `c · 1`, the coefficient `T_{021}` of `X ⊗ Z ⊗ Y` in
`[h₁₂, h₂₃] / 2i` is `c²`. -/
theorem triple_scalar (c : ℂ) :
    triple (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) (c • (1 : Matrix (Fin 3) (Fin 3) ℂ)) 0 2 1 =
      c * c := by
  simp [triple, cross]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX
