import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.K 4 4 ≠ 0 ∧ (∀ i j : Fin 8, ¬ ((i = 2 ∧ j = 2) ∨ (i = 4 ∧ j = 4)) → p.K i j = 0) ∧ (∀ i : Fin 8, i ≠ 2 → i ≠ 4 → p.v i = 0)

theorem equivalent (p : Parameters) : beg p ↔ reference p := by
  simp only [beg, reference, Ne, Prod.mk.injEq, not_or, and_imp, diagonalPotential]

end ReviewChecks
