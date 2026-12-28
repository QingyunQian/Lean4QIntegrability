import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.K 0 1 ≠ 0 ∧ (∀ i j : Fin 8, (i ≠ 0 ∨ j ≠ 1) → p.K i j = 0) ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0)

theorem equivalent (p : Parameters) : kitaevD p ↔ reference p := by
  simp only [kitaevD, reference, singleChannel, Ne, Prod.mk.injEq, not_and_or, onlyV5]

end ReviewChecks
