import Lean4QIntegrability.Models.RydbergBlockade4.Conditions

open Lean4QIntegrability Lean4QIntegrability.RydbergBlockade4

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (z c : ℝ), z ≠ 0 ∧ z ≠ 1 ∧ z ≠ -1 ∧ c ≠ 0 ∧ (let h := z^2 - 1; let g := 2*z^2 / (1 - z^2); let y := (1 - 7*z^4 + 2*z^6) / (z^2 * (z^2 - 1)); p.a = c * (-1 / z) ∧ p.b = c * (z / 2) ∧ p.u = c * (y - 3*h - 4*g) ∧ p.v = c * (h + 2*g) ∧ p.w = c * g ∧ p.k = c)

theorem equivalent (p : Parameters) :
    doubleGolden p ↔ reference p := by
  cases p
  simp only [doubleGolden, reference, exists_and_left, scaledGolden, Parameters.mk.injEq]

end ReviewChecks
