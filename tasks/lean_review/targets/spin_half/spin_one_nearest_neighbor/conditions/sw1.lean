import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => p.K 2 2 * p.K 4 4 ≠ 0 ∧ p.K 0 0 = p.K 1 1 ∧ p.K 0 1 = -(p.K 1 0) ∧ (p.K 0 0 ≠ 0 ∨ p.K 0 1 ≠ 0) ∧ (∀ i : Fin 8, i ≠ 4 → p.v i = 0) ∧ (∀ a b : Fin 8, ¬ ((a < 2 ∧ b < 2) ∨ (a = 2 ∧ b = 2) ∨ (a = 4 ∧ b = 4)) → p.K a b = 0)

theorem equivalent (p : Parameters) : sw1 p ↔ reference p := by
  simp only [sw1, activeDipoles, axialTR, onlyV5, Ne, Prod.mk.injEq, not_and_or, and_assoc]
  constructor
  · rintro ⟨d0, a0, d7, a7, d3, a3, off, hv, h22, x0, h44, h77, h76, h33, h35⟩
    refine ⟨mul_ne_zero h22 h44, d0, a0, x0, hv, ?_⟩
    intro i j hs
    have h66 := d7.symm.trans h77
    have h67 : p.K 6 7 = 0 := by simpa [h76] using a7.symm
    by_cases t76 : i = 7 ∧ j = 6
    · obtain ⟨rfl, rfl⟩ := t76
      exact h76
    by_cases t67 : i = 6 ∧ j = 7
    · obtain ⟨rfl, rfl⟩ := t67
      exact h67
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
      fin_cases i <;> first | exact absurd (by decide) hs | exact h77 | exact h66 | exact h33 | exact h55
    apply off i j h <;> omega
  · rintro ⟨hm, d0, a0, x0, hv, zero⟩
    obtain ⟨h22, h44⟩ := mul_ne_zero_iff.mp hm
    have z77 := zero 7 7 (by decide)
    have z66 := zero 6 6 (by decide)
    have z76 := zero 7 6 (by decide)
    have z67 := zero 6 7 (by decide)
    have z33 := zero 3 3 (by decide)
    have z55 := zero 5 5 (by decide)
    have z35 := zero 3 5 (by decide)
    have z53 := zero 5 3 (by decide)
    refine ⟨d0, a0, z77.trans z66.symm, by simp [z76, z67], z33.trans z55.symm, by simp [z35, z53], ?_, hv, h22, x0, h44, z77, z76, z33, z35⟩
    intro i j h h01 h10 h76 h67 h35 h53
    apply zero
    omega

end ReviewChecks
