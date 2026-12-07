import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 3, p.J i j = p.J j i) ∧ (∃ (a : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℝ), (∀ k, a k ≠ 0) ∧ (∀ k l, k ≠ l → a k ≠ a l) ∧ (∀ k, ∃ i, v k i ≠ 0) ∧ (∀ k i, p.J i 0 * v k 0 + p.J i 1 * v k 1 + p.J i 2 * v k 2 = a k * v k i)) ∧ (∃ i : Fin 3, p.b i ≠ 0)

end ReviewChecks
