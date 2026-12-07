import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions

open Lean4QIntegrability Lean4QIntegrability.SpinHalfNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ i j : Fin 3, p.J i j ≠ p.J j i

theorem equivalent (p : Parameters) : nonsymmetricExchange p ↔ reference p := by
  classical
  unfold nonsymmetricExchange symmetricExchange reference
  rw [Matrix.IsSymm.ext_iff]
  push Not
  exact ⟨fun ⟨i, j, h⟩ => ⟨j, i, h⟩, fun ⟨i, j, h⟩ => ⟨j, i, h⟩⟩

end ReviewChecks
