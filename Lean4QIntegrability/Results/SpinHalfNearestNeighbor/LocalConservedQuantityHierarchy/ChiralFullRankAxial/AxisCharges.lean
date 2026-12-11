module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial.Twist
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.EndpointCharges
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.EndpointRange
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Hierarchy
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.PhysicalTransfer

/-! Charges for the two axial XXZ charts commute with every longitudinal
field, so each charge preserves the number of down spins. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial

open Lean4QIntegrability.SpinHalfNearestNeighbor
open XXZAxialField

private theorem siteZ {N : ℕ} (j : Fin N) : Op.site Pauli.Z.matrix j =
    Matrix.diagonal (fun s : Config N => (1 - 2 * ((s j).val : ℂ))) := by
  ext s t
  rw [NoHigherLocalCharges.IsingMixed.site_apply]
  by_cases same : s = t
  · subst t
    have entry (x : Fin 2) : Pauli.Z.matrix x x = 1 - 2 * (x.val : ℂ) := by fin_cases x <;> norm_num [Pauli.matrix]
    simp [entry]
  · rw [Matrix.diagonal_apply_ne _ same]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp same
    by_cases ij : i = j
    · subst i
      have zero (x y : Fin 2) (ne : x ≠ y) : Pauli.Z.matrix x y = 0 := by
        fin_cases x <;> fin_cases y <;> simp_all [Pauli.matrix]
      rw [zero _ _ hi, zero_mul]
    · have h := Finset.prod_eq_zero (s := Finset.univ.erase j) (Finset.mem_erase.mpr ⟨ij, Finset.mem_univ _⟩)
          (f := fun i : Fin N => (1 : Matrix (Fin 2) (Fin 2) ℂ) (s i) (t i)) (Matrix.one_apply_ne hi)
      rw [h, mul_zero]

theorem totalZ (N : ℕ) : ∑ j : Fin N, Op.site Pauli.Z.matrix j =
    Matrix.diagonal (fun s : Config N => ((N : ℂ) - 2 * (number s : ℂ))) := by
  simp only [siteZ]
  ext s t
  by_cases same : s = t
  · subst t
    simp [number, Matrix.sum_apply, Finset.sum_sub_distrib, Finset.mul_sum]
  · simp [Matrix.sum_apply, same]

private theorem neutral_of_all_fields {N : ℕ} {Q : RingOp N} (J K : ℝ)
    (conserved : ∀ b : ℝ, Commute Q (hamiltonian .periodic (axisParameters J K b) N)) :
    Neutral Q := by
  let Z := ∑ j : Fin N, Op.site Pauli.Z.matrix j
  have diff : hamiltonian .periodic (axisParameters J K 1) N -
      hamiltonian .periodic (axisParameters J K 0) N = Z := by
    simp [hamiltonian, axisParameters, bondDensity, axis, Fin.sum_univ_three, Z]
  have commute := (conserved 1).sub_right (conserved 0)
  rw [diff, show Z = _ from totalZ N] at commute
  intro s t nz
  have e := congrArg (fun A : RingOp N => A s t) commute.eq
  simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at e
  have h : (number s : ℂ) = (number t : ℂ) := by
    apply (mul_left_cancel₀ nz)
    linear_combination e / 2
  exact_mod_cast h

/-- At every sufficiently long ring and every active order these XXZ observables
are neutral, Hermitian, mutually commuting and of the asserted exact range. -/
theorem exists_neutral_axis_charges (J K : ℝ) (nz : J ≠ 0) (different : K ≠ J) :
    ∃ Q : (N : ℕ) → ℕ → RingOp N, ∀ N, 2 ≤ N →
      (∀ k, Neutral (Q N k) ∧ (Q N k).IsHermitian ∧
        ∀ b : ℝ, Commute (Q N k) (hamiltonian .periodic (axisParameters J K b) N)) ∧
      (∀ m n, Commute (Q N m) (Q N n)) ∧
      ∀ k, 0 < k → 2 * (k + 1) ≤ N →
        Q N k ∈ Chain.rangeLE (Fin 2) .periodic N (k+1) ∧ Q N k ∉ Chain.rangeLE (Fin 2) .periodic N k := by
  classical
  by_cases endpoint : K = -J
  · subst K
    refine ⟨NegativeEndpoint.conservedCharge, fun N hN => ⟨?_, NegativeEndpoint.conservedCharge_commute N, ?_⟩⟩
    · intro k
      have h (b : ℝ) := NegativeEndpoint.conservedCharge_commute_hamiltonian hN (axisParameters J (-J) b) J rfl rfl rfl k
      exact ⟨neutral_of_all_fields J (-J) h, NegativeEndpoint.conservedCharge_isHermitian N k, h⟩
    · intro k pos room
      have mem := NegativeEndpoint.logCoeff_mem_range (N := N) (k := k) (by omega)
      have scaled := Submodule.smul_mem _ (NegativeEndpoint.chargePhase N k) mem
      exact ⟨Submodule.add_mem _ scaled (XXX.adjoint_local scaled), NegativeEndpoint.conservedCharge_notMem pos (by omega)⟩
  · have pos : K / J ≠ 1 := fun e => different ((div_eq_one_iff_eq nz).mp e)
    have neg : K / J ≠ -1 := fun e => endpoint (by simpa using (div_eq_iff nz).mp e)
    obtain ⟨q, qnz, reg, weights, _⟩ := exists_commuting_transfer (axisParameters J K 0) J K rfl rfl rfl nz pos neg
    have eq : q ^ 2 + 1 = 2 * q * (↑(K / J) : ℂ) := by
      rw [Complex.ofReal_div, ← mul_div_assoc, eq_div_iff (by exact_mod_cast nz : (J : ℂ) ≠ 0)]
      exact weights.symm
    refine ⟨conservedCharge q, fun N hN => ⟨?_, ?_, ?_⟩⟩
    · intro k
      have h (b : ℝ) := hermitianLogCoeff_commute_hamiltonian hN (axisParameters J K b) J K rfl rfl rfl q qnz reg weights k (chargePhase q N k)
      exact ⟨neutral_of_all_fields J K h, hermitianComponent_isHermitian _ _, h⟩
    · exact fun m n => hermitianLogCoeff_commute (K / J) q eq (sub_ne_zero.mpr reg) (by omega) m n _ _
    · intro k pos room
      have mem := logCoeff_mem_range (N := N) (k := k) q (sub_ne_zero.mpr reg) (by omega)
      have scaled := Submodule.smul_mem _ (chargePhase q N k) mem
      exact ⟨Submodule.add_mem _ scaled (XXX.adjoint_local scaled), conservedCharge_notMem q qnz (sub_ne_zero.mpr reg) pos (by omega)⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial
