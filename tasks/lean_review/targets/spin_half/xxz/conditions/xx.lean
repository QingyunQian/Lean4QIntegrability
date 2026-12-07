import Lean4QIntegrability.Models.XXZ.Conditions

open Lean4QIntegrability Lean4QIntegrability.XXZ

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.Δ = 0 ∧ ∀ (N : ℕ) (j : Fin N), p.h N j = 0

theorem equivalent (p : Parameters) :
    xx p ↔ reference p :=
  ⟨fun h => ⟨h.2, h.1⟩, fun h => ⟨h.2, h.1⟩⟩

end ReviewChecks
