import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ i j : Fin 8, p.K i j ≠ p.K j i

theorem equivalent (p : Parameters) : nonsymmetricExchange p ↔ reference p := by
  simp [nonsymmetricExchange, reference, ← Matrix.ext_iff, not_forall]

end ReviewChecks
