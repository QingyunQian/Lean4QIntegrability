import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 3, p.J i j = p.J j i) ∧ (∃ i k : Fin 3, p.J i k ≠ 0 ∧ (∀ j l : Fin 3, p.J i k * p.J j l = p.J j k * p.J i l) ∧ (∃ t : ℝ, ∀ j : Fin 3, p.b j = t * p.J j k))

theorem equivalent (p : Parameters) : isingLongitudinal p ↔ reference p := by
  unfold isingLongitudinal symmetricExchange reference
  rw [symmetric_iff_entries]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨rank, field⟩
    obtain ⟨i, j, h⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
    have minors := rank_le_one_iff_minors.mp rank.le
    have pivot := fun k l => minors i k j l
    exact ⟨i, j, h, fun k l => (pivot k l).trans (mul_comm _ _),
      (fieldInImage_iff_pivot p h pivot).mp field⟩
  · rintro ⟨i, j, h, minors, field⟩
    have pivot := fun k l => (minors k l).trans (mul_comm _ _)
    have pos := rank_pos_iff_entry.mpr ⟨i, j, h⟩
    have le : p.J.rank ≤ 1 := by
      conv_lhs => rw [eq_outer_of_pivot h pivot]
      exact Matrix.rank_vecMulVec_le _ _
    exact ⟨by omega, (fieldInImage_iff_pivot p h pivot).mpr field⟩

end ReviewChecks
