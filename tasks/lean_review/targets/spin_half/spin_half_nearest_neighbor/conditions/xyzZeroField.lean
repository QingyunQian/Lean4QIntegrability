import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 3, p.J i j = p.J j i) ∧ (∀ i : Fin 3, p.b i = 0) ∧ (let eig := fun (t : ℝ) => ∃ v : Fin 3 → ℝ, (∃ i : Fin 3, v i ≠ 0) ∧ (∀ i : Fin 3, p.J i 0 * v 0 + p.J i 1 * v 1 + p.J i 2 * v 2 = t * v i); ∃ a b c : ℝ, a < b ∧ b < c ∧ a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ eig a ∧ eig b ∧ eig c)

theorem equivalent (p : Parameters) : xyzZeroField p ↔ reference p := by
  unfold xyzZeroField symmetricExchange reference
  rw [symmetric_iff_entries]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨r, d, z⟩
    obtain ⟨a, nz, ev⟩ := ordered_eigenpairs_of_full p r d
    exact ⟨fun i => congrFun z i, a 0, a 1, a 2, a.strictMono (by decide : (0 : Fin 3) < 1),
      a.strictMono (by decide : (1 : Fin 3) < 2), nz 0, nz 1, nz 2, ev 0, ev 1, ev 2⟩
  · rintro ⟨z, a, b, c, ab, bc, na, nb, nc, ea, eb, ec⟩
    let vals : Fin 3 → ℝ := ![a, b, c]
    have inj : Function.Injective vals := by
      intro i j
      fin_cases i <;> fin_cases j <;> simp_all [vals, ab.ne, bc.ne, (ab.trans bc).ne,
        ab.ne', bc.ne', (ab.trans bc).ne']
    have nz (i) : vals i ≠ 0 := by fin_cases i <;> assumption
    have ev (i) : ∃ v, eigenpair p (vals i) v := by fin_cases i <;> assumption
    obtain ⟨r, d⟩ := full_rank_of_three_eigenpairs p inj nz ev
    exact ⟨r, d, funext z⟩

end ReviewChecks
