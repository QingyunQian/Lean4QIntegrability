import Lean4QIntegrability.Models.XXZ.Conditions

open Lean4QIntegrability Lean4QIntegrability.XXZ

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ (N : ℕ) (j : Fin N), p.h N j = 0) ∧ p.Δ = 1

theorem equivalent (p : Parameters) :
    xxx p ↔ reference p := Iff.rfl

end ReviewChecks
