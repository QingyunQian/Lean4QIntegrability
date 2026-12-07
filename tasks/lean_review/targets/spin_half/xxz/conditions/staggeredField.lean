import Lean4QIntegrability.Models.XXZ.Conditions

open Lean4QIntegrability Lean4QIntegrability.XXZ

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ hs : ℝ, hs * p.Δ ≠ 0 ∧ ∀ N : ℕ, 0 < N → Even N → ∀ j : Fin N, p.h N j = (-1 : ℝ) ^ (j : ℕ) * hs

theorem equivalent (p : Parameters) :
    staggeredField p ↔ reference p := Iff.rfl

def referenceSizes : ℕ → Prop :=
  fun (N : ℕ) => Even N

theorem sizesEquivalent (N : ℕ) :
    0 < N → (N ∈ staggeredFieldSizes ↔ referenceSizes N) :=
  fun _ => Iff.rfl

end ReviewChecks
