import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Rotation

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => let g : Fin 8 → Fin 8 → ℝ := fun i j => if (i = 1 ∧ j = 0) ∨ (i = 6 ∧ j = 7) then 1 else if (i = 0 ∧ j = 1) ∨ (i = 7 ∧ j = 6) then -1 else if i = 5 ∧ j = 3 then 2 else if i = 3 ∧ j = 5 then -2 else 0; (∀ i, (∑ k : Fin 8, g i k * p.v k) = 0) ∧ (∀ i j, (∑ k : Fin 8, g i k * p.K k j) = (∑ k : Fin 8, p.K i k * g k j))

theorem equivalent (p : Parameters) :
    u1 p ↔ reference p := by
  rw [u1_iff_generator, ← Matrix.ext_iff, funext_iff]
  rfl

end ReviewChecks
