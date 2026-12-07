import Lean4QIntegrability.Criteria.ReshetikhinCondition.Basic
import Mathlib.Tactic.NormNum

open Lean4QIntegrability Lean4QIntegrability.ReshetikhinCondition
namespace ReviewChecks

noncomputable def alternating : ChainFamily .periodic where
  dim := 2
  sizes := {N | 2 ≤ N}
  positive _ h := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
  hamiltonian N _ := if Even N then 0 else (N : ℂ) • 1

noncomputable def onlyTwo : ChainFamily .periodic where
  dim := 2
  sizes := {N | 2 ≤ N}
  positive _ h := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
  hamiltonian N _ := if N = 2 then (2 : ℂ) • 1 else 0

noncomputable def scalarFamily : ChainFamily .periodic where
  dim := 2
  sizes := {N | 2 ≤ N}
  positive _ h := Nat.lt_of_lt_of_le (by decide : 0 < 2) h
  hamiltonian N _ := (N : ℂ) • 1

private noncomputable def singleSize : ChainFamily .periodic where
  dim := 2
  sizes := {2}
  positive N h := by obtain rfl : N = 2 := h; decide
  hamiltonian _ _ := 0

private theorem singleSizeBounded : ¬ ∀ m : ℕ, ∃ N ∈ singleSize.sizes, m ≤ N := by
  intro h
  obtain ⟨N, allowed, large⟩ := h 3
  obtain rfl : N = 2 := allowed
  omega

private theorem unbounded : ∀ m : ℕ, ∃ N ∈ {N : ℕ | 2 ≤ N}, m ≤ N :=
  fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩

end ReviewChecks
