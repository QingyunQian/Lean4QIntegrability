module

public import Lean4QIntegrability.Criteria.NoHigherCompressedLocalCharges.ConstantWords
public import Lean4QIntegrability.Criteria.NoHigherCompressedLocalCharges.Stability
public import Mathlib.Data.Fintype.EquivFin
import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples

@[expose] public section

namespace Lean4QIntegrability.NoHigherCompressedLocalCharges

variable {b : Boundary} {H : PhysicalChainFamily b}

theorem zero_interaction_range (zero : ∀ L (hL : L ∈ H.sizes), H.hamiltonian L hL = 0) :
    Locality.IsInteractionRange H.sizes H.withinRange 0 := by
  refine ⟨⟨0, ?_⟩, fun _ _ => Nat.zero_le _⟩
  intro L hL _
  unfold PhysicalChainFamily.withinRange
  rw [zero L hL]
  exact Submodule.zero_mem _

/-- In dimension one every physical operator is already a scalar. -/
theorem of_one_dimensional (zero : ∀ L (hL : L ∈ H.sizes), H.hamiltonian L hL = 0)
    (one : ∀ L hL, Fintype.card (H.Basis L hL) = 1) : Satisfies H := by
  refine ⟨0, zero_interaction_range zero, fun _ _ => ⟨0, ?_⟩⟩
  intro L hL _ Q _ _
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.mp (one L hL)
  have scalar : Q = Q i i • (1 : H.Phys L hL) := by
    ext x y
    rw [hi x, hi y, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [scalar]
  exact Submodule.smul_mem _ _ (H.one_mem_localSpace L hL _)

/-- With the identity embedding, a conserved first-site operator escapes range zero. -/
theorem not_of_unconstrained_zero {C : ChainFamily b} (hd : 2 ≤ C.dim)
    (unbounded : ∀ m : ℕ, ∃ L ∈ C.sizes, m ≤ L)
    (zero : ∀ L (hL : L ∈ C.sizes), C.hamiltonian L hL = 0) : ¬ Satisfies C.toPhysical := by
  rintro ⟨r, hr, bound⟩
  have range := zero_interaction_range (H := C.toPhysical) zero
  obtain rfl := hr.unique range
  obtain ⟨B, hB⟩ := bound 1 (by decide)
  obtain ⟨L, hL, large⟩ := unbounded B
  obtain ⟨Q, hQ, above⟩ := NoHigherLocalCharges.exists_one_site_not_range_zero b hd (C.positive L hL)
  have small := hB L hL large Q
  rw [C.toPhysical_localSpace, C.toPhysical_hamiltonian, C.toPhysical_localSpace, zero L hL] at small
  exact above (small hQ (Commute.zero_left Q))

/-- Range-three counterexamples on an unbounded subsequence defeat every threshold. -/
theorem not_of_cofinal_range_three (hr : Locality.IsInteractionRange H.sizes H.withinRange 2)
    (witness : ∀ B : ℕ, ∃ L, ∃ hL : L ∈ H.sizes, B ≤ L ∧
      ∃ Q ∈ H.localSpace L hL 3, Q ∉ H.localSpace L hL 2 ∧ Commute (H.hamiltonian L hL) Q) :
    ¬ Satisfies H := by
  rintro ⟨r, h, bound⟩
  obtain rfl := h.unique hr
  obtain ⟨B, hB⟩ := bound 3 (by decide)
  obtain ⟨L, hL, large, Q, hQ, above, comm⟩ := witness B
  exact above (hB L hL large Q hQ comm)

end Lean4QIntegrability.NoHigherCompressedLocalCharges
