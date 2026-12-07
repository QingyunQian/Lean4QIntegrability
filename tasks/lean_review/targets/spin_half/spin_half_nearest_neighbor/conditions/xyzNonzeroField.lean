import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 3, p.J i j = p.J j i) ∧ (∃ (a : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ), (∀ k, a k ≠ 0) ∧ (∀ k l, k ≠ l → a k ≠ a l) ∧ (∀ k, ∃ i, v k i ≠ 0) ∧ (∀ k i, p.J i 0 * v k 0 + p.J i 1 * v k 1 + p.J i 2 * v k 2 = a k * v k i)) ∧ (∃ i : Fin 3, p.b i ≠ 0)

theorem equivalent (p : Parameters) : xyzNonzeroField p ↔ reference p := by
  unfold xyzNonzeroField symmetricExchange reference
  rw [symmetric_iff_entries]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r, d, field⟩
    obtain ⟨a, nz, ev⟩ := ordered_eigenpairs_of_full p r d
    choose v hv using ev
    exact ⟨⟨a, v, nz, fun _ _ h => a.injective.ne h, fun i => (hv i).1, fun i => (hv i).2⟩,
      by simpa [funext_iff] using field⟩
  · rintro ⟨⟨a, v, nz, inj, ne, ev⟩, field⟩
    have injective : Function.Injective a := fun i j h => by
      by_contra neq
      exact inj i j neq h
    obtain ⟨r, d⟩ := full_rank_of_three_eigenpairs p injective nz (fun i => ⟨v i, ne i, ev i⟩)
    exact ⟨r, d, by simpa [funext_iff] using field⟩

end ReviewChecks
