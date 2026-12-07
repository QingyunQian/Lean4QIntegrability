module

public import Lean4QIntegrability.Models.XXZ.Basic
public import Lean4QIntegrability.Knowledge.Pauli.NearestNeighbor

@[expose] public section

namespace Lean4QIntegrability.XXZ

/-- The Hamiltonian is self-adjoint on every boundary, at all parameters and sizes. -/
theorem hamiltonian_isHermitian (b : Boundary) (p : Parameters) (N : ℕ) :
    (hamiltonian b p N).IsHermitian := by
  have real (r : ℝ) {A : Op (Fin 2) (Fin N)} (h : A.IsHermitian) :
      ((r : ℂ) • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]
  have field : (∑ j ∈ b.starts N 1, (p.h N j : ℂ) • Op.site (Pauli.matrix .Z) j).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun j _ => (real _ (Pauli.site_isHermitian .Z j)).eq
  exact (((Pauli.bondSum_isHermitian b .X N).add (Pauli.bondSum_isHermitian b .Y N)).add
    (real _ (Pauli.bondSum_isHermitian b .Z N))).add field

/-- The Hamiltonian is a sum of terms on at most two consecutive sites of the boundary. -/
theorem hamiltonian_mem_rangeLE (b : Boundary) (p : Parameters) (N : ℕ) :
    hamiltonian b p N ∈ Chain.rangeLE (Fin 2) b N 2 :=
  Submodule.add_mem _
    (Submodule.add_mem _
      (Submodule.add_mem _ (Pauli.bondSum_mem_rangeLE b .X N) (Pauli.bondSum_mem_rangeLE b .Y N))
      (Submodule.smul_mem _ _ (Pauli.bondSum_mem_rangeLE b .Z N)))
    (Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Pauli.site_mem_rangeLE b .Z j))

end Lean4QIntegrability.XXZ
