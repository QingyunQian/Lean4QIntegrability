module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Regularity

/-! The periodic XXZ exchange is the logarithmic derivative of its transfer
matrix up to scale and a scalar identity. A uniform axial field preserves
commutation with the entire transfer family. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters hamiltonian)

/-- The regular logarithmic derivative reconstructs the exchange on every ring
of length at least two. The scalar correction counts one term per oriented
bond, including the two bonds at length two. The uniform field is arbitrary. -/
theorem hamiltonian_eq_logarithmic_derivative {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (J K : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, K]) (q : ℂ) (nz : q ≠ 0) (reg : q ^ 2 ≠ 1)
    (weights : 2 * q * (K : ℂ) = (q ^ 2 + 1) * (J : ℂ)) :
    hamiltonian .periodic p N = ((J : ℂ) / q) •
      ((q ^ 2 - 1) • (deriv (transfer q N) 1 * (transfer q N 1)⁻¹) -
        N • (((3 * q ^ 2 - 1) / 2) • 1)) + NoHigherLocalCharges.XXX.field p N := by
  rw [hamiltonian_eq_sum_derivatives hN p J K shape q nz reg weights,
    logarithmic_derivative q reg, ← derivative_mul_swap, logarithmic_derivative_one hN q reg]
  simp only [Chain.translationSum, Boundary.starts, Op.embed_smul, Op.embed_sub, Op.embed_one,
    ← Finset.smul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [smul_comm ((3 * q ^ 2 - 1) / 2) N]

/-- Every spectral value commutes with the periodic XXZ Hamiltonian when the
uniform field is directed along the anisotropy axis. -/
theorem hamiltonian_commute_transfer {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (J K : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, K]) (hx : p.b 0 = 0) (hy : p.b 1 = 0)
    (q z : ℂ) (nz : q ≠ 0) (reg : q ^ 2 ≠ 1)
    (weights : 2 * q * (K : ℂ) = (q ^ 2 + 1) * (J : ℂ)) :
    Commute (hamiltonian .periodic p N) (transfer q N z) := by
  rw [hamiltonian_eq_logarithmic_derivative hN p J K shape q nz reg weights]
  apply Commute.add_left _ (axial_field_commute p hx hy q z N)
  have scalar := ((Commute.one_left (transfer q N z)).smul_left ((3 * q ^ 2 - 1) / 2)).smul_left N
  exact (((logarithmic_derivative_commute hN q z reg).smul_left (q ^ 2 - 1)).sub_left
    scalar).smul_left ((J : ℂ) / q)

/-- A real nonisotropic anisotropy away from both endpoints admits one regular
complex parameter for all ring lengths and spectral values. -/
theorem exists_commuting_transfer (p : Parameters) (J K : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, K]) (hx : p.b 0 = 0) (hy : p.b 1 = 0)
    (planar : J ≠ 0) (pos : K / J ≠ 1) (neg : K / J ≠ -1) :
    ∃ q : ℂ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ 2 * q * (K : ℂ) = (q ^ 2 + 1) * (J : ℂ) ∧
      ∀ (N : ℕ), 2 ≤ N → ∀ z : ℂ, Commute (hamiltonian .periodic p N) (transfer q N z) := by
  have pos' : ((K / J : ℝ) : ℂ) ≠ 1 := by exact_mod_cast pos
  have neg' : ((K / J : ℝ) : ℂ) ≠ -1 := by exact_mod_cast neg
  obtain ⟨q, nz, reg, equation⟩ := exists_regular_parameter _ pos' neg'
  have weights : 2 * q * (K : ℂ) = (q ^ 2 + 1) * (J : ℂ) := by
    rw [equation, Complex.ofReal_div, mul_assoc (2 * q), div_mul_cancel₀ _ (by exact_mod_cast planar)]
  exact ⟨q, nz, reg, weights, fun _ hN z =>
    hamiltonian_commute_transfer hN p J K shape hx hy q z nz reg weights⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
