import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.K 0 1 ≠ 0 ∧ (∀ a b : Fin 8, (a ≠ 0 ∨ b ≠ 1) → p.K a b = 0) ∧ (∀ a : Fin 8, p.v a = 0)

theorem equivalent (p : Parameters) : kitaev p ↔ reference p := by
  simp only [kitaev, reference, singleChannel, Ne, Prod.mk.injEq, not_and_or, funext_iff, Pi.zero_apply]

end ReviewChecks
