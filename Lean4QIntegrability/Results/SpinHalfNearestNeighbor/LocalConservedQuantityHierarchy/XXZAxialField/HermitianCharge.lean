module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.LogCommutation
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas

/-! Two Hermitian components reconstruct a complex charge, so one component
retains a strict locality lower bound even for a complex anisotropy parameter. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters hamiltonian hamiltonian_isHermitian)

/-- The Hermitian observable obtained from a complex operator with a chosen phase. -/
noncomputable def hermitianComponent {ι : Type*} (A : Matrix ι ι ℂ) (phase : ℂ) : Matrix ι ι ℂ :=
  phase • A + (phase • A).conjTranspose

theorem hermitianComponent_isHermitian {ι : Type*} (A : Matrix ι ι ℂ) (phase : ℂ) :
    (hermitianComponent A phase).IsHermitian := Matrix.isHermitian_add_transpose_self _

/-- An operator outside a complex linear subspace has a Hermitian component
outside the same space at phase one or i. -/
theorem hermitianComponent_notMem {ι : Type*} (V : Submodule ℂ (Matrix ι ι ℂ))
    (A : Matrix ι ι ℂ) (outside : A ∉ V) :
    hermitianComponent A 1 ∉ V ∨ hermitianComponent A Complex.I ∉ V := by
  by_contra! both
  apply outside
  have reconstruct : A = (2 : ℂ)⁻¹ • (hermitianComponent A 1 -
      Complex.I • hermitianComponent A Complex.I) := by
    ext s t
    simp only [hermitianComponent, one_smul, Matrix.conjTranspose_smul, Complex.star_def,
      Complex.conj_I, Matrix.smul_apply, Matrix.sub_apply, Matrix.add_apply, smul_eq_mul]
    linear_combination (A s t - A.conjTranspose s t) / 2 * Complex.I_mul_I
  rw [reconstruct]
  exact V.smul_mem _ (V.sub_mem both.1 (V.smul_mem _ both.2))

/-- The order-k six-vertex logarithm has a Hermitian component of range at least k+1. -/
theorem hermitianLogCoeff_notMem {N k : ℕ} (q : ℂ) (nz : q ≠ 0) (reg : q ^ 2 - 1 ≠ 0)
    (positive : 0 < k) (room : 2 * k < N) :
    ∃ phase : ℂ, (phase = 1 ∨ phase = Complex.I) ∧
      hermitianComponent (logCoeff q N k) phase ∉ Chain.rangeLE Spin .periodic N k := by
  have h := hermitianComponent_notMem _ _ (logCoeff_not_mem_range q nz reg positive room)
  rcases h with real | imag
  · exact ⟨1, Or.inl rfl, real⟩
  · exact ⟨Complex.I, Or.inr rfl, imag⟩

private theorem commute_adjoints {ι : Type*} [Fintype ι] {A B : Matrix ι ι ℂ} (h : Commute A B) :
    Commute A.conjTranspose B.conjTranspose := by
  unfold Commute SemiconjBy at *
  simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h.symm

/-- All Hermitian components of all logarithmic orders commute for the same
physical anisotropy, including components obtained with different phases. -/
theorem hermitianLogCoeff_commute {N : ℕ} (Δ : ℝ) (q : ℂ)
    (relation : q ^ 2 + 1 = 2 * q * Δ) (reg : q ^ 2 - 1 ≠ 0) (pos : 0 < N)
    (m n : ℕ) (a b : ℂ) :
    Commute (hermitianComponent (logCoeff q N m) a) (hermitianComponent (logCoeff q N n) b) := by
  simp only [hermitianComponent, Matrix.conjTranspose_smul]
  apply Commute.add_left <;> apply Commute.add_right
  · exact ((logCoeff_commute q reg pos m n).smul_left a).smul_right b
  · exact ((logCoeff_commute_adjoint Δ q relation reg pos m n).smul_left a).smul_right _
  · exact ((logCoeff_commute_adjoint Δ q relation reg pos n m).symm.smul_left _).smul_right b
  · exact ((commute_adjoints (logCoeff_commute q reg pos m n)).smul_left _).smul_right _

/-- Taking a Hermitian component preserves commutation with the physical
Hamiltonian including its arbitrary uniform longitudinal field. -/
theorem hermitianLogCoeff_commute_hamiltonian {N : ℕ} (hN : 2 ≤ N) (p : Parameters) (J K : ℝ)
    (shape : p.J = Matrix.diagonal ![J, J, K]) (hx : p.b 0 = 0) (hy : p.b 1 = 0)
    (q : ℂ) (nz : q ≠ 0) (reg : q ^ 2 ≠ 1) (weights : 2 * q * (K : ℂ) = (q ^ 2 + 1) * (J : ℂ))
    (n : ℕ) (a : ℂ) : Commute (hermitianComponent (logCoeff q N n) a) (hamiltonian .periodic p N) := by
  have h := logCoeff_commute_hamiltonian hN p J K shape hx hy q nz reg weights n
  have adj := commute_adjoints h
  rw [(hamiltonian_isHermitian .periodic p N).eq] at adj
  rw [hermitianComponent, Matrix.conjTranspose_smul]
  exact (h.smul_left a).add_left (adj.smul_left _)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
