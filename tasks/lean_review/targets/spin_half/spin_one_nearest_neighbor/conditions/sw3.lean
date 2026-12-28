import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.K 2 2 ≠ 0 ∧ p.K 0 0 = p.K 1 1 ∧ p.K 0 1 = -(p.K 1 0) ∧ (p.K 0 0 ≠ 0 ∨ p.K 0 1 ≠ 0) ∧ p.K 7 7 = p.K 6 6 ∧ p.K 7 6 = -(p.K 6 7) ∧ (p.K 7 7 ≠ 0 ∨ p.K 7 6 ≠ 0) ∧ p.K 3 3 = p.K 5 5 ∧ p.K 3 5 = -(p.K 5 3) ∧ (p.K 3 3 ≠ 0 ∨ p.K 3 5 ≠ 0) ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0) ∧ (∀ i j : Fin 8, ¬ (((i = 0 ∨ i = 1) ∧ (j = 0 ∨ j = 1)) ∨ (i = 2 ∧ j = 2) ∨ ((i = 6 ∨ i = 7) ∧ (j = 6 ∨ j = 7)) ∨ ((i = 3 ∨ i = 5) ∧ (j = 3 ∨ j = 5))) → p.K i j = 0)

theorem equivalent (p : Parameters) : sw3 p ↔ reference p := by
  simp only [sw3, activeDipoles, axialTR, onlyV5, Ne, Prod.mk.injEq, not_and_or, and_assoc]
  constructor
  · rintro ⟨d0, a0, d7, a7, d3, a3, off, hv, h22, x0, h44, x7, x3⟩
    refine ⟨h22, d0, a0, x0, d7, a7, x7, d3, a3, x3, hv, ?_⟩
    intro i j hs
    by_cases h : i = j
    · subst j
      fin_cases i <;> first | exact absurd (by decide) hs | exact h44
    apply off i j h <;> omega
  · rintro ⟨h22, d0, a0, x0, d7, a7, x7, d3, a3, x3, hv, zero⟩
    have z44 := zero 4 4 (by decide)
    refine ⟨d0, a0, d7, a7, d3, a3, ?_, hv, h22, x0, z44, x7, x3⟩
    intro i j h h01 h10 h76 h67 h35 h53
    apply zero
    omega

end ReviewChecks
