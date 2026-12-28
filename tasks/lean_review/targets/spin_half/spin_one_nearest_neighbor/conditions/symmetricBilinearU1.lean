import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Rotation
import Mathlib.Tactic.FinCases

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => (∀ i j : Fin 8, (i ≠ j ∨ 3 ≤ i) → p.K i j = 0) ∧ p.K 0 0 = p.K 1 1 ∧ (∀ i : Fin 8, i ≠ 2 → i ≠ 4 → p.v i = 0)

theorem equivalent (p : Parameters) :
    symmetricBilinearU1 p ↔ reference p := by
  constructor
  · rintro ⟨hs, hf⟩
    obtain ⟨hπ, d, b, c, e⟩ := (bilinear_u1_iff hs).mp hf
    obtain ⟨k, m, x, y, u, w⟩ := (bilinear_pi_iff hs).mp hπ
    have sym (i j : Fin 8) : p.K i j = p.K j i := congrFun (congrFun hs.1 i) j
    refine ⟨?_, d, ?_⟩
    · intro i j hij
      by_cases hi : 3 ≤ i
      · exact hs.2 i j (Or.inl hi)
      by_cases hj : 3 ≤ j
      · exact hs.2 i j (Or.inr hj)
      have ei : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      have ej : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases ei with rfl | rfl | rfl <;> rcases ej with rfl | rfl | rfl <;>
        first
        | exact b
        | exact k
        | exact m
        | exact (sym 1 0).trans b
        | exact (sym 2 0).trans k
        | exact (sym 2 1).trans m
        | exact absurd hij (by decide)
    · intro i
      fin_cases i <;> simp [x, y, u, w, c, e]
  · rintro ⟨hz, he, hv⟩
    have hs : symmetricBilinear p := by
      constructor
      · ext i j
        by_cases h : i = j
        · subst j; rfl
        · exact (hz i j (Or.inl h)).trans (hz j i (Or.inl (Ne.symm h))).symm
      · intro i j h
        apply hz
        omega
    refine ⟨hs, (bilinear_u1_iff hs).mpr ⟨(bilinear_pi_iff hs).mpr ?_, he,
      hz 0 1 (by decide), hv 3 (by decide) (by decide), hv 5 (by decide) (by decide)⟩⟩
    exact ⟨hz 0 2 (by decide), hz 1 2 (by decide), hv 0 (by decide) (by decide),
      hv 1 (by decide) (by decide), hv 6 (by decide) (by decide), hv 7 (by decide) (by decide)⟩

end ReviewChecks
