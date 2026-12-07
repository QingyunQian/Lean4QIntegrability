import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (a c t : ℝ) (u : Fin 3 → ℝ), a ≠ 0 ∧ c ≠ 0 ∧ a ≠ c ∧ u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 ∧ (∀ i, p.J i i = a + (c - a) * u i * u i) ∧ (∀ i j, i ≠ j → p.J i j = (c - a) * u i * u j) ∧ (∀ i, p.b i = t * u i)

theorem equivalent (p : Parameters) : xxzAxialField p ↔ reference p := by
  constructor
  · rintro ⟨s, r, d, b⟩
    obtain ⟨a, c, u, na, nc, ne, unit, h⟩ := (uniaxial_iff p).mp ⟨s, r, d⟩
    obtain ⟨t, field⟩ := (fieldOnSimpleAxis_iff_multiple p unit ne h).mp b
    obtain ⟨diag, off⟩ := (axialMatrix_eq_iff_entries p a c u).mp h
    exact ⟨a, c, t, u, na, nc, ne, by simpa [dotProduct, Fin.sum_univ_three] using unit,
      diag, off, field⟩
  · rintro ⟨a, c, t, u, na, nc, ne, len, diag, off, field⟩
    have unit : dotProduct u u = 1 := by simpa [dotProduct, Fin.sum_univ_three] using len
    have h := (axialMatrix_eq_iff_entries p a c u).mpr ⟨diag, off⟩
    obtain ⟨s, r, d⟩ := (uniaxial_iff p).mpr ⟨a, c, u, na, nc, ne, unit, h⟩
    exact ⟨s, r, d, (fieldOnSimpleAxis_iff_multiple p unit ne h).mpr ⟨t, field⟩⟩

end ReviewChecks
