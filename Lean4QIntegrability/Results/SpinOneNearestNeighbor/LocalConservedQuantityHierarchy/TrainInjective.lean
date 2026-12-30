module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainSlices
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Endpoint injectivity for the two spectral tangents

Two differences of off-diagonal slices isolate the raising and
lowering matrices with opposite signs at the two transitions.
Their common commutant consists of the scalars when b+c is nonzero.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
open BLBQ (singlet form form_symm)
open Lean4QIntegrability.ReshetikhinCondition (swapDensity)
attribute [local instance] LieRing.ofAssociativeRing

private def up : AuxC := !![0,1,0; 0,0,-1; 0,0,0]
private def down : AuxC := !![0,0,0; 1,0,0; 0,-1,0]

private theorem scalar_of_entries (A : AuxC) (a : A 0 0 = A 2 2)
    (b : A 0 1 = 0) (c : A 0 2 = 0) (d : A 1 0 = 0) (e : A 1 1 = A 2 2)
    (f : A 1 2 = 0) (g : A 2 0 = 0) (h : A 2 1 = 0) : ∃ z : ℂ, A = z • (1 : AuxC) := by
  refine ⟨A 2 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b, c, d, e, f, g, h]


private theorem detects (A : AuxC) (h0 : ⁅up, A⁆ = 0) (h1 : ⁅down, A⁆ = 0) :
    ∃ z : ℂ, A = z • (1 : AuxC) := by
  have e00 := congrFun (congrFun (h0) 0) 0
  have e01 := congrFun (congrFun (h0) 0) 1
  have e03 := congrFun (congrFun (h0) 1) 0
  have e05 := congrFun (congrFun (h0) 1) 2
  have e08 := congrFun (congrFun (h0) 2) 2
  have e10 := congrFun (congrFun (h1) 0) 0
  have e11 := congrFun (congrFun (h1) 0) 1
  have e18 := congrFun (congrFun (h1) 2) 2
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply,
    Fin.sum_univ_three] at e00 e01 e03 e05 e08 e10 e11 e18
  apply scalar_of_entries
  · linear_combination (norm := (simp [up]))
      -e01 + e05
  · linear_combination (norm := (simp [down]))
      -e10
  · linear_combination (norm := (simp [down]))
      e11
  · linear_combination (norm := (simp [up]))
      e00
  · linear_combination (norm := (simp [up]))
      e05
  · linear_combination (norm := (simp [down]))
      -e18
  · linear_combination (norm := (simp [up]))
      -e03
  · linear_combination (norm := (simp [up]))
      e08

private theorem right {a b c : ℂ} (ne : b + c ≠ 0) {u : Bond}
    (low : Lower (combination a b c - u))
    (X : AuxC) (tr : X.trace = 0) (cm : Commute u (Op.site X 1)) : X = 0 := by
  have test {i j : Site} (neq : i ≠ j) := nonscalar_part low X cm neq
  have e : slice (combination a b c) 1 0 - slice (combination a b c) 2 1 =
      (b + c) • up := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [slice, combination, swapDensity, singlet, form, up, funext_iff,
        Fin.forall_fin_succ]
    ring
  have f : slice (combination a b c) 0 1 - slice (combination a b c) 1 2 =
      (b + c) • down := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [slice, combination, swapDensity, singlet, form, down, funext_iff,
        Fin.forall_fin_succ]
    ring
  have a0 : ⁅up, X⁆ = 0 := by
    apply (smul_eq_zero.mp (show (b + c) • ⁅up, X⁆ = 0 by
      rw [← smul_lie, ← e, sub_lie, test (by decide : (1 : Site) ≠ 0),
        test (by decide : (2 : Site) ≠ 1), sub_self])).resolve_left ne
  have a1 : ⁅down, X⁆ = 0 := by
    apply (smul_eq_zero.mp (show (b + c) • ⁅down, X⁆ = 0 by
      rw [← smul_lie, ← f, sub_lie, test (by decide : (0 : Site) ≠ 1),
        test (by decide : (1 : Site) ≠ 2), sub_self])).resolve_left ne
  obtain ⟨z,rfl⟩ := detects X a0 a1
  simp [Matrix.trace_smul] at tr
  simp [tr]

private theorem mirror_combination (a b c : ℂ) :
    mirror (combination a b c) = combination a b c := by
  ext s t
  have eq : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 := by
    constructor
    · rintro rfl; exact ⟨rfl, rfl⟩
    · rintro ⟨x,y⟩; funext i; fin_cases i <;> assumption
  simp only [mirror, combination, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
    swapDensity, singlet, Matrix.one_apply, eq]
  have flip : ![s 1, s 0] = ![t 1, t 0] ↔ s 1 = t 1 ∧ s 0 = t 0 := by
    simp [funext_iff, Fin.forall_fin_succ]
  simp [flip, and_comm, form_symm (s 1) (s 0), form_symm (t 1) (t 0)]

theorem injective (a b c : ℂ) (ne : b + c ≠ 0) :
    HokkyoNonintegrability.InjectiveInteraction (strictPart (combination a b c)) := by
  intro X tr
  have low := lower_strict (combination a b c)
  refine ⟨fun cm => ?_, right ne low X tr⟩
  have other := low.mirror
  rw [mirror_sub, mirror_combination] at other
  apply right ne other X tr
  have e := congrArg mirror cm.eq
  rwa [mirror_mul, mirror_mul, mirror_site] at e

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
