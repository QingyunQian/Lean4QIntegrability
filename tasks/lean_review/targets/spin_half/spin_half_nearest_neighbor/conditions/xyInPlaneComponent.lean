import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 3, p.J i j = p.J j i) ∧ (p.J 0 0 * (p.J 1 1 * p.J 2 2 - p.J 1 2 * p.J 2 1) - p.J 0 1 * (p.J 1 0 * p.J 2 2 - p.J 1 2 * p.J 2 0) + p.J 0 2 * (p.J 1 0 * p.J 2 1 - p.J 1 1 * p.J 2 0) = 0) ∧ (∃ i j k l : Fin 3, p.J i k * p.J j l ≠ p.J i l * p.J j k) ∧ (∃ i : Fin 3, p.J i 0 * p.b 0 + p.J i 1 * p.b 1 + p.J i 2 * p.b 2 ≠ 0)

theorem equivalent (p : Parameters) : xyInPlaneComponent p ↔ reference p := by
  unfold xyInPlaneComponent symmetricExchange reference
  rw [symmetric_iff_entries, rank_two_iff_minor_and_det, det_by_first_row]
  simp only [ne_eq, mulVec_zero_iff_rows, not_forall]
  tauto

end ReviewChecks
