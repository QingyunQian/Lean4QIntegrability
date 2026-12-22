module

public import Lean4QIntegrability.Core.Blockade.Symmetry
public import Mathlib.LinearAlgebra.UnitaryGroup

/-! # Excitation parity in a chosen region of a constrained chain -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L : ℕ} {b : Boundary} {s : Finset (Fin L)} {i : Fin L}

/-- The diagonal sign associated with the number of excitations in `s`. -/
def regionSign (b : Boundary) (s : Finset (Fin L)) : Phys b L :=
  Matrix.diagonal fun u => (-1 : ℂ) ^ ∑ i ∈ s, (u.val i).val

theorem regionSign_univ : regionSign b (Finset.univ : Finset (Fin L)) = chirality b L := rfl

theorem regionSign_empty : regionSign b (∅ : Finset (Fin L)) = 1 := by
  simp [regionSign]

theorem regionSign_hermitian (b : Boundary) (s : Finset (Fin L)) :
    (regionSign b s).IsHermitian := by
  ext u v
  by_cases h : u = v <;> simp [regionSign, Matrix.conjTranspose_apply, h, Ne.symm]

theorem regionSign_sq (b : Boundary) (s : Finset (Fin L)) :
    regionSign b s * regionSign b s = 1 := by
  ext u v
  by_cases h : u = v <;> simp [regionSign, Matrix.one_apply, h, ← mul_pow]

theorem regionSign_unitary (b : Boundary) (s : Finset (Fin L)) :
    regionSign b s ∈ Matrix.unitaryGroup (Basis b L) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, (regionSign_hermitian b s).eq]
  exact regionSign_sq b s

private theorem unchanged {u v : Basis b L} (h : ChangesAt i u v) (outside : i ∉ s) :
    (∑ j ∈ s, (u.val j).val) = ∑ j ∈ s, (v.val j).val := by
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h.1 j (fun e => outside (e.symm ▸ hj))]

/-- An allowed flip inside the region changes its excitation parity. -/
theorem flip_regionSign_of_mem (b : Boundary) (inside : i ∈ s) :
    flip b i * regionSign b s = regionSign b s * (-flip b i) := by
  ext u v
  rw [regionSign, Matrix.mul_diagonal, Matrix.diagonal_mul, Matrix.neg_apply, flip_entry]
  by_cases h : ChangesAt i u v
  · rw [ite_eq_left h, one_mul, ← Finset.sum_erase_add _ _ inside,
      ← Finset.sum_erase_add s (fun j => (u.val j).val) inside, unchanged h (Finset.notMem_erase _ _)]
    have ne := h.2
    rcases (show ((u.val i).val = 0 ∧ (v.val i).val = 1) ∨
        ((u.val i).val = 1 ∧ (v.val i).val = 0) by omega) with ⟨hu, hv⟩ | ⟨hu, hv⟩ <;>
      simp [hu, hv, pow_succ]
  · simp [h]

/-- Outside the region, an allowed flip preserves its excitation parity. -/
theorem flip_regionSign_of_notMem (b : Boundary) (outside : i ∉ s) :
    Commute (flip b i) (regionSign b s) := by
  rw [commute_iff_eq]
  ext u v
  rw [regionSign, Matrix.mul_diagonal, Matrix.diagonal_mul, flip_entry]
  by_cases h : ChangesAt i u v
  · simp [h, unchanged h outside]
  · simp [h]

end
end Lean4QIntegrability.Blockade
