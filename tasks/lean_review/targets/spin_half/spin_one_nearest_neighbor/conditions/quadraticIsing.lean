import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.K 2 2 * p.v 3 ≠ 0 ∧ (∀ i j : Fin 8, (i ≠ 2 ∨ j ≠ 2) → p.K i j = 0) ∧ (∀ i : Fin 8, i ≠ 3 → i ≠ 4 → p.v i = 0)

theorem equivalent (p : Parameters) : quadraticIsing p ↔ reference p := by
  simp only [quadraticIsing, reference, singleChannel, Ne, Prod.mk.injEq, not_and_or]

end ReviewChecks
