import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ a c : ℝ, a ≠ 0 ∧ c ≠ 0 ∧ a ≠ c ∧ ∃ u : Fin 3 → ℝ, u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 ∧ (∀ i j : Fin 3, (i = j → p.J i j = a + (c - a) * u i * u j) ∧ (i ≠ j → p.J i j = (c - a) * u i * u j)) ∧ ∃ t : ℝ, ∀ i : Fin 3, p.b i = t * u i

theorem equivalent (p : Parameters) : xxzAxialField p ↔ reference p := by
  constructor
  · rintro ⟨s, r, d, b⟩
    obtain ⟨a, c, u, na, nc, ne, unit, h⟩ := (uniaxial_iff p).mp ⟨s, r, d⟩
    obtain ⟨diag, off⟩ := (axialMatrix_eq_iff_entries p a c u).mp h
    refine ⟨a, c, na, nc, ne, u, ?_, ?_, (fieldOnSimpleAxis_iff_multiple p unit ne h).mp b⟩
    · simpa [dotProduct, Fin.sum_univ_three] using unit
    · intro i j
      exact ⟨fun eq => eq ▸ diag i, off i j⟩
  · rintro ⟨a, c, na, nc, ne, u, len, entries, field⟩
    have unit : dotProduct u u = 1 := by simpa [dotProduct, Fin.sum_univ_three] using len
    have h := (axialMatrix_eq_iff_entries p a c u).mpr
      ⟨fun i => (entries i i).1 rfl, fun i j => (entries i j).2⟩
    obtain ⟨s, r, d⟩ := (uniaxial_iff p).mpr ⟨a, c, u, na, nc, ne, unit, h⟩
    exact ⟨s, r, d, (fieldOnSimpleAxis_iff_multiple p unit ne h).mpr field⟩

end ReviewChecks
