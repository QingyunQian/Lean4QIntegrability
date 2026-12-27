import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ a b : Fin 8, ((a ≠ 2 ∧ a ≠ 4) ∨ (b ≠ 2 ∧ b ≠ 4)) → p.K a b = 0) ∧ (∀ a : Fin 8, (a ≠ 2 ∧ a ≠ 4) → p.v a = 0)

theorem equivalent (p : Parameters) : classicalDiagonal p ↔ reference p := by
  simp only [classicalDiagonal, reference, diagonalPotential, not_and_or, not_or, and_imp]

end ReviewChecks
