import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 3, p.J i j = p.J j i) ∧ (∃ i : Fin 3, p.b i ≠ 0) ∧ (∃ a b c : ℝ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ (∀ t : ℝ, (t = a ∨ t = b ∨ t = c) → ∃ v : Fin 3 → ℝ, (∃ k : Fin 3, v k ≠ 0) ∧ (∀ i : Fin 3, p.J i 0 * v 0 + p.J i 1 * v 1 + p.J i 2 * v 2 = t * v i)))

theorem equivalent (p : Parameters) : xyzNonzeroField p ↔ reference p := by
  unfold xyzNonzeroField symmetricExchange reference
  rw [symmetric_iff_entries]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r, d, field⟩
    obtain ⟨a, nz, ev⟩ := ordered_eigenpairs_of_full p r d
    refine ⟨by simpa [funext_iff] using field, a 0, a 1, a 2, nz 0, nz 1, nz 2,
      a.injective.ne (by decide), a.injective.ne (by decide), a.injective.ne (by decide), ?_⟩
    rintro t (rfl | rfl | rfl)
    · exact ev 0
    · exact ev 1
    · exact ev 2
  · rintro ⟨field, a, b, c, na, nb, nc, ab, ac, bc, eigen⟩
    let vals : Fin 3 → ℝ := ![a, b, c]
    have inj : Function.Injective vals := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all [vals, Ne.symm ab, Ne.symm ac, Ne.symm bc]
    have nz (i) : vals i ≠ 0 := by fin_cases i <;> assumption
    have ev (i) : ∃ v, eigenpair p (vals i) v := by
      apply eigen
      fin_cases i <;> simp [vals]
    obtain ⟨r, d⟩ := full_rank_of_three_eigenpairs p inj nz ev
    exact ⟨r, d, by simpa [funext_iff] using field⟩

end ReviewChecks
