module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.HermitianCharge

/-! A common sequence of Hermitian conserved operators for every sufficiently
long nondegenerate axial six-vertex chain, with a strict lower range at each order. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters hamiltonian)

/-- Use the Hermitian real component when it detects the required range, and
the imaginary component otherwise. The same choice is used in every pairwise
commutation test for this ring and order. -/
noncomputable def chargePhase (q : ℂ) (N k : ℕ) : ℂ := by
  classical
  exact if hermitianComponent (logCoeff q N k) 1 ∈ Chain.rangeLE Spin .periodic N k then Complex.I else 1

noncomputable def conservedCharge (q : ℂ) (N k : ℕ) : Op Spin (Fin N) :=
  hermitianComponent (logCoeff q N k) (chargePhase q N k)

theorem conservedCharge_notMem {N k : ℕ} (q : ℂ) (nonzero : q ≠ 0) (reg : q ^ 2 - 1 ≠ 0)
    (pos : 0 < k) (room : 2 * k < N) : conservedCharge q N k ∉ Chain.rangeLE Spin .periodic N k := by
  classical
  obtain ⟨a, ha, outside⟩ := hermitianLogCoeff_notMem q nonzero reg pos room
  unfold conservedCharge chargePhase
  split
  · rename_i inside
    rcases ha with rfl | rfl
    · exact (outside inside).elim
    · exact outside
  · assumption

/-- One spectral anisotropy supplies the whole family simultaneously at all
sizes and orders. Couplings and the uniform axial field are real and arbitrary
subject to J ≠ 0 and K/J ≠ ±1. -/
theorem exists_conserved_family (p : Parameters) (J K : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, K]) (hx : p.b 0 = 0) (hy : p.b 1 = 0)
    (planar : J ≠ 0) (pos : K / J ≠ 1) (neg : K / J ≠ -1) :
    ∃ q : ℂ, q ≠ 0 ∧ q ^ 2 ≠ 1 ∧ ∀ N, 2 ≤ N →
      (∀ k, (conservedCharge q N k).IsHermitian ∧ Commute (conservedCharge q N k) (hamiltonian .periodic p N)) ∧
      (∀ m n, Commute (conservedCharge q N m) (conservedCharge q N n)) ∧
      ∀ k, 0 < k → 2 * k < N → conservedCharge q N k ∉ Chain.rangeLE Spin .periodic N k := by
  obtain ⟨q, nz, reg, weights, _⟩ := exists_commuting_transfer p J K shape hx hy planar pos neg
  have relation : q ^ 2 + 1 = 2 * q * (↑(K / J) : ℂ) := by
    rw [Complex.ofReal_div, ← mul_div_assoc, eq_div_iff (by exact_mod_cast planar : (J : ℂ) ≠ 0)]
    exact weights.symm
  refine ⟨q, nz, reg, fun N hN => ⟨fun k => ⟨hermitianComponent_isHermitian _ _,
    hermitianLogCoeff_commute_hamiltonian hN p J K shape hx hy q nz reg weights k _⟩, ?_, ?_⟩⟩
  · exact fun m n => hermitianLogCoeff_commute (K / J) q relation (sub_ne_zero.mpr reg) (by omega) m n _ _
  · exact fun _ hk room => conservedCharge_notMem q nz (sub_ne_zero.mpr reg) hk room

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
