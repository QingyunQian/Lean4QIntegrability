import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (a c : ℝ) (u : Fin 3 → ℝ), u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 ∧ a ≠ 0 ∧ c ≠ 0 ∧ a ≠ c ∧ (∀ i, p.J i i = a + (c - a) * u i * u i) ∧ (∀ i j, i ≠ j → p.J i j = (c - a) * u i * u j) ∧ (∃ i j, p.b i * u j ≠ p.b j * u i)

theorem equivalent (p : Parameters) : xxzOffAxisField p ↔ reference p := by
  constructor
  · rintro ⟨s, r, d, b⟩
    obtain ⟨a, c, u, na, nc, ne, unit, h⟩ := (uniaxial_iff p).mp ⟨s, r, d⟩
    obtain ⟨diag, off⟩ := (axialMatrix_eq_iff_entries p a c u).mp h
    exact ⟨a, c, u, by simpa [dotProduct, Fin.sum_univ_three] using unit, na, nc, ne,
      diag, off, (not_multiple_iff_minor unit).mp (b ∘ (fieldOnSimpleAxis_iff_multiple p unit ne h).mpr)⟩
  · rintro ⟨a, c, u, len, na, nc, ne, diag, off, field⟩
    have unit : dotProduct u u = 1 := by simpa [dotProduct, Fin.sum_univ_three] using len
    have h := (axialMatrix_eq_iff_entries p a c u).mpr ⟨diag, off⟩
    obtain ⟨s, r, d⟩ := (uniaxial_iff p).mpr ⟨a, c, u, na, nc, ne, unit, h⟩
    exact ⟨s, r, d, (not_multiple_iff_minor unit).mpr field ∘ (fieldOnSimpleAxis_iff_multiple p unit ne h).mp⟩

end ReviewChecks
