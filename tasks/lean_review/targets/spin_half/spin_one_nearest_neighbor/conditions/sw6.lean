import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.K 2 2 ≠ 0 ∧ p.K 0 0 = p.K 1 1 ∧ p.K 0 1 = -(p.K 1 0) ∧ (p.K 0 0 ≠ 0 ∨ p.K 0 1 ≠ 0) ∧ p.K 7 7 = p.K 6 6 ∧ p.K 7 6 = -(p.K 6 7) ∧ (p.K 7 7 ≠ 0 ∨ p.K 7 6 ≠ 0) ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0) ∧ (∀ i j : Fin 8, ¬ ((i < 2 ∧ j < 2) ∨ (i = 2 ∧ j = 2) ∨ (6 ≤ i ∧ 6 ≤ j)) → p.K i j = 0)

theorem equivalent (p : Parameters) : sw6 p ↔ reference p := by
  simp only [sw6, activeDipoles, axialTR, onlyV5, Ne, Prod.mk.injEq, not_and_or, and_assoc]
  constructor
  · rintro ⟨d0, a0, d7, a7, d3, a3, off, hv, h22, x0, h44, x7, h33, h35⟩
    refine ⟨h22, d0, a0, x0, d7, a7, x7, hv, ?_⟩
    intro i j hs
    have h55 := d3.symm.trans h33
    have h53 : p.K 5 3 = 0 := by simpa [h35] using a3.symm
    by_cases t35 : i = 3 ∧ j = 5
    · obtain ⟨rfl, rfl⟩ := t35
      exact h35
    by_cases t53 : i = 5 ∧ j = 3
    · obtain ⟨rfl, rfl⟩ := t53
      exact h53
    by_cases h : i = j
    · subst j
      fin_cases i <;> first | exact absurd (by decide) hs | exact h44 | exact h33 | exact h55
    apply off i j h <;> omega
  · rintro ⟨h22, d0, a0, x0, d7, a7, x7, hv, zero⟩
    have z44 := zero 4 4 (by decide)
    have z33 := zero 3 3 (by decide)
    have z55 := zero 5 5 (by decide)
    have z35 := zero 3 5 (by decide)
    have z53 := zero 5 3 (by decide)
    refine ⟨d0, a0, d7, a7, z33.trans z55.symm, by simp [z35, z53], ?_, hv, h22, x0, z44, x7, z33, z35⟩
    intro i j h h01 h10 h76 h67 h35 h53
    apply zero
    omega

end ReviewChecks
