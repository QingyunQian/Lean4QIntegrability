module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Basic
public import Lean4QIntegrability.Knowledge.Pauli.NearestNeighbor

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor

private theorem real_smul_hermitian {N} (r : ℝ) {A : Op (Fin 2) (Fin N)}
    (h : A.IsHermitian) : ((r : ℂ) • A).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]

private theorem sum_hermitian {ι : Type*} [Fintype ι] {N} {A : ι → Op (Fin 2) (Fin N)}
    (h : ∀ i, (A i).IsHermitian) : (∑ i, A i).IsHermitian := by
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i _ => (h i).eq

theorem bondDensity_isHermitian (p : Parameters) : (bondDensity p).IsHermitian :=
  sum_hermitian fun _ => sum_hermitian fun _ =>
    real_smul_hermitian _ (PauliString.toOp_isHermitian _)

theorem hamiltonian_isHermitian (bc : Boundary) (p : Parameters) (N : ℕ) :
    (hamiltonian bc p N).IsHermitian := by
  unfold hamiltonian
  apply Matrix.IsHermitian.add
  · split
    · exact Chain.translationSum_isHermitian _ _ (bondDensity_isHermitian p)
    · exact Matrix.isHermitian_zero
  · exact sum_hermitian fun _ => real_smul_hermitian _ (sum_hermitian fun j =>
      Pauli.site_isHermitian _ j)

theorem hamiltonian_mem_rangeLE (bc : Boundary) (p : Parameters) (N : ℕ) :
    hamiltonian bc p N ∈ Chain.rangeLE (Fin 2) bc N 2 := by
  unfold hamiltonian
  apply Submodule.add_mem
  · split
    · exact Chain.translationSum_mem_rangeLE _ le_rfl _
    · exact Submodule.zero_mem _
  · exact Submodule.sum_mem _ fun _ _ => Submodule.smul_mem _ _ (Submodule.sum_mem _ fun j _ =>
      Pauli.site_mem_rangeLE _ _ j)

end Lean4QIntegrability.SpinHalfNearestNeighbor
