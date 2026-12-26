import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Rank

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ a b : Fin 8, p.K a b = p.K b a) ∧ (∀ a b : Fin 8, (3 ≤ a.val ∨ 3 ≤ b.val) → p.K a b = 0) ∧ (p.K 0 0 * (p.K 1 1 * p.K 2 2 - p.K 1 2 * p.K 2 1) - p.K 0 1 * (p.K 1 0 * p.K 2 2 - p.K 1 2 * p.K 2 0) + p.K 0 2 * (p.K 1 0 * p.K 2 1 - p.K 1 1 * p.K 2 0) ≠ 0)

theorem equivalent (p : Parameters) :
    rankThree p ↔ reference p := by
  exact rankThree_iff_det p

end ReviewChecks
