import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.K 2 2 ≠ 0 ∧ (∀ i j : Fin 8, i ≠ 2 ∨ j ≠ 2 → p.K i j = 0) ∧ (∀ i : Fin 8, i ≠ 2 → p.v i = 0)

theorem equivalent (p : Parameters) : classicalIsing p ↔ reference p := by
  simp only [classicalIsing, reference, singleChannel, Ne, Prod.mk.injEq, not_and_or]

end ReviewChecks
