import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ a : ℝ, a ≠ 0 ∧ (∀ i : Fin 3, p.J i i = a) ∧ (∀ i j : Fin 3, i ≠ j → p.J i j = 0)

theorem equivalent (p : Parameters) : xxx p ↔ reference p := by
  rw [full_rank_scalar_iff]
  constructor
  · rintro ⟨a, nz, h⟩
    exact ⟨a, nz, fun i => by simp [h], fun i j ne => by simp [h, ne]⟩
  · rintro ⟨a, nz, diag, off⟩
    refine ⟨a, nz, Matrix.ext fun i j => ?_⟩
    by_cases h : i = j
    · subst j; simpa using diag i
    · simpa [Matrix.one_apply, h] using off i j h

end ReviewChecks
