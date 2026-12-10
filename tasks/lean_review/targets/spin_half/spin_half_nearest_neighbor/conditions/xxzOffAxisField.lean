import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (a c : ℝ) (u : Fin 3 → ℝ), a ≠ 0 ∧ c ≠ 0 ∧ a + c ≠ 0 ∧ u 0 * u 0 + u 1 * u 1 + u 2 * u 2 = 1 ∧ (∀ i j : Fin 3, p.J i j = (if i = j then a else 0) + c * u i * u j) ∧ ¬ (∃ t : ℝ, ∀ i : Fin 3, p.b i = t * u i)

theorem equivalent (p : Parameters) : xxzOffAxisField p ↔ reference p := by
  constructor
  · rintro ⟨s, r, d, b⟩
    obtain ⟨a, c, u, na, nc, ne, unit, h⟩ := (uniaxial_iff p).mp ⟨s, r, d⟩
    obtain ⟨diag, off⟩ := (axialMatrix_eq_iff_entries p a c u).mp h
    refine ⟨a, c - a, u, na, sub_ne_zero.mpr ne.symm, by simpa using nc, ?_, ?_,
      b ∘ (fieldOnSimpleAxis_iff_multiple p unit ne h).mpr⟩
    · simpa [dotProduct, Fin.sum_univ_three] using unit
    · intro i j
      by_cases eq : i = j
      · subst j; simpa using diag i
      · simpa [eq] using off i j eq
  · rintro ⟨a, c, u, na, nc, nsum, len, entries, field⟩
    have unit : dotProduct u u = 1 := by simpa [dotProduct, Fin.sum_univ_three] using len
    have ne : a ≠ a + c := by simpa using nc
    have h := (axialMatrix_eq_iff_entries p a (a + c) u).mpr
      ⟨fun i => by simpa using entries i i, fun i j diff => by simpa [diff] using entries i j⟩
    obtain ⟨s, r, d⟩ := (uniaxial_iff p).mpr ⟨a, a + c, u, na, nsum, ne, unit, h⟩
    exact ⟨s, r, d, field ∘ (fieldOnSimpleAxis_iff_multiple p unit ne h).mp⟩

end ReviewChecks
