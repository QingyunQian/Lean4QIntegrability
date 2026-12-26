import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ a b : Fin 8, p.K a b = p.K b a) ∧ (∃ a b : Fin 8, (3 ≤ a.val ∨ 3 ≤ b.val) ∧ p.K a b ≠ 0)

theorem equivalent (p : Parameters) : symmetricMultipolar p ↔ reference p := by
  simp [symmetricMultipolar, reference, bilinear, ← Matrix.ext_iff, not_forall]

end ReviewChecks
