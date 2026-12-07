import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 3, p.J i j = p.J j i) ∧ (∃ i j : Fin 3, p.J i j ≠ 0) ∧ (∀ i j k l : Fin 3, p.J i k * p.J j l = p.J i l * p.J j k) ∧ (∀ j : Fin 3, p.b 0 * p.J 0 j + p.b 1 * p.J 1 j + p.b 2 * p.J 2 j = 0) ∧ (∃ i : Fin 3, p.b i ≠ 0)

theorem equivalent (p : Parameters) : isingTransverse p ↔ reference p := by
  unfold isingTransverse symmetricExchange reference
  rw [symmetric_iff_entries, fieldPerpImage_iff_columns, ← rank_pos_iff_entry,
    ← rank_le_one_iff_minors]
  have field : p.b ≠ 0 ↔ ∃ i, p.b i ≠ 0 := by simp [funext_iff]
  rw [field]
  constructor
  · rintro ⟨hs, r, h⟩
    exact ⟨hs, by omega, by omega, h⟩
  · rintro ⟨hs, pos, le, h⟩
    exact ⟨hs, by omega, h⟩

end ReviewChecks
