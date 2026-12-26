import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.K 0 0 = p.K 1 1 ∧ p.K 0 1 = -p.K 1 0 ∧ p.K 7 7 = p.K 6 6 ∧ p.K 7 6 = -p.K 6 7 ∧ p.K 3 3 = p.K 5 5 ∧ p.K 3 5 = -p.K 5 3 ∧ (∀ i j : Fin 8, ¬ (i = j ∨ (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 7 ∧ j = 6) ∨ (i = 6 ∧ j = 7) ∨ (i = 3 ∧ j = 5) ∨ (i = 5 ∧ j = 3)) → p.K i j = 0) ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0)

theorem equivalent (p : Parameters) : axialTR p ↔ reference p := by
  simp only [axialTR, reference, onlyV5, Prod.mk.injEq, Ne, not_or, and_imp, and_assoc]

end ReviewChecks
