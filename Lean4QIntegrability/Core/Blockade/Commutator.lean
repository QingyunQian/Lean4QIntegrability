module

public import Lean4QIntegrability.Core.Blockade.Representative
public import Lean4QIntegrability.Core.Lattice.Commutator

/-! # Locality of compressed commutators

One projector-commuting representative suffices for both products in
a commutator. Its two extra sites and the shared site of overlapping
blocks give an overhead of one site over the sum of ranges. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

variable {L k r : ℕ} {b : Boundary}

/-- Compression preserves closure under adjoints on either boundary. -/
theorem conjTranspose_mem_localSpace {P : Phys b L} (p : P ∈ localSpace b L k) :
    P.conjTranspose ∈ localSpace b L k := by
  obtain ⟨A, hA, rfl⟩ := p
  exact ⟨_, Chain.conjTranspose_mem_rangeLE hA, compress_conjTranspose A⟩

/-- If the left operand commutes with the blockade projector, the other
operand can be an arbitrary representative of its compression. -/
theorem compress_lie_of_commute_left {A : Op (Fin 2) (Fin L)}
    (hA : Commute A (projector b L)) (C : Op (Fin 2) (Fin L)) :
    compress b L ⁅A, C⁆ = ⁅compress b L A, compress b L C⁆ := by
  rw [Ring.lie_def, Ring.lie_def, map_sub, compress_mul_of_preserves C (preserves_of_commute hA),
    compress_mul, hA.eq]
  simp only [compress_eq, projector, ← Matrix.mul_assoc, inclusion_isometry, Matrix.one_mul]

/-- The commutator of compressed k-local and r-local operators on a ring
has a representative of range at most k+r+1. No preservation assumption
is needed on the original representatives. -/
theorem lie_mem_localSpace {P Q : Phys .periodic L} (p : P ∈ localSpace .periodic L k)
    (q : Q ∈ localSpace .periodic L r) :
    ⁅P, Q⁆ ∈ localSpace .periodic L (k + r + 1) := by
  by_cases full : L ≤ k + r + 1
  · refine ⟨_, ?_, compress_extend ⁅P, Q⁆⟩
    rw [Chain.rangeLE_top full]
    exact Submodule.mem_top
  obtain ⟨A, hA, commute, rfl⟩ := exists_representative (by omega) p
  obtain ⟨C, hC, rfl⟩ := q
  refine ⟨_, ?_, compress_lie_of_commute_left commute C⟩
  rw [show k + r + 1 = k + 2 + r - 1 by omega]
  exact Chain.lie_mem_rangeLE hA hC

end Lean4QIntegrability.Blockade
