module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainSlices
import Mathlib.Tactic.FinCases

/-!
# Detecting strict interactions by two weighted ladders

The coefficients in each ladder can be unequal. There is no condition
on their relative phases. Diagonal perturbations of a two-site density
do not affect the off-diagonal probes.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
attribute [local instance] LieRing.ofAssociativeRing

def raise (a b : ℂ) : AuxC := !![0,a,0; 0,0,b; 0,0,0]
def lower (c d : ℂ) : AuxC := !![0,0,0; c,0,0; 0,d,0]

def Ladders (h : Bond) : Prop :=
  ∃ a b c d z : ℂ, a ≠ 0 ∧ b ≠ 0 ∧ c ≠ 0 ∧ d ≠ 0 ∧
    slice h 1 0 + z • slice h 2 1 = raise a b ∧
    slice h 0 1 + z • slice h 1 2 = lower c d

private theorem scalar_of_entries (A : AuxC) (a : A 0 0 = A 2 2)
    (b : A 0 1 = 0) (c : A 0 2 = 0) (d : A 1 0 = 0) (e : A 1 1 = A 2 2)
    (f : A 1 2 = 0) (g : A 2 0 = 0) (h : A 2 1 = 0) : ∃ z : ℂ, A = z • (1 : AuxC) := by
  refine ⟨A 2 2, ?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a, b, c, d, e, f, g, h]

private theorem detects (A : AuxC) {a b c d : ℂ}
    (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) (hd : d ≠ 0)
    (h0 : ⁅raise a b, A⁆ = 0) (h1 : ⁅lower c d, A⁆ = 0) : ∃ z : ℂ, A = z • (1 : AuxC) := by
  have e00 := congrFun (congrFun (h0) 0) 0
  have e01 := congrFun (congrFun (h0) 0) 1
  have e03 := congrFun (congrFun (h0) 1) 0
  have e05 := congrFun (congrFun (h0) 1) 2
  have e08 := congrFun (congrFun (h0) 2) 2
  have e10 := congrFun (congrFun (h1) 0) 0
  have e11 := congrFun (congrFun (h1) 0) 1
  have e18 := congrFun (congrFun (h1) 2) 2
  simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at e00 e01 e03 e05 e08 e10 e11 e18
  have e₁ : A 1 1 = A 0 0 := by
    apply mul_left_cancel₀ ha
    simpa [raise, sub_eq_zero, mul_comm] using e01
  have e₂ : A 2 2 = A 1 1 := by
    apply mul_left_cancel₀ hb
    simpa [raise, sub_eq_zero, mul_comm] using e05
  refine scalar_of_entries A (e₁.symm.trans e₂.symm) ?_ ?_ ?_ e₂.symm ?_ ?_ ?_
  · simpa [lower, hc] using e10
  · simpa [lower, hd] using e11
  · simpa [raise, ha] using e00
  · simpa [lower, hd] using e18
  · simpa [raise, hb] using e03
  · simpa [raise, hb] using e08

private theorem Ladders.trivial {h u : Bond} (r : Ladders h) (low : Lower (h - u))
    (X : AuxC) (tr : X.trace = 0) (cm : Commute u (Op.site X 1)) : X = 0 := by
  obtain ⟨a,b,c,d,z,ha,hb,hc,hd,e,f⟩ := r
  have test {i j : Site} (neq : i ≠ j) := nonscalar_part low X cm neq
  have h0 : ⁅raise a b, X⁆ = 0 := by
    rw [← e, add_lie, smul_lie, test (by decide : (1 : Site) ≠ 0),
      test (by decide : (2 : Site) ≠ 1), smul_zero, add_zero]
  have h1 : ⁅lower c d, X⁆ = 0 := by
    rw [← f, add_lie, smul_lie, test (by decide : (0 : Site) ≠ 1),
      test (by decide : (1 : Site) ≠ 2), smul_zero, add_zero]
  obtain ⟨z,rfl⟩ := detects X ha hb hc hd h0 h1
  simp [Matrix.trace_smul] at tr
  simp [tr]

theorem Ladders.injective {h : Bond} (r : Ladders h) (l : Ladders (mirror h)) :
    HokkyoNonintegrability.InjectiveInteraction (strictPart h) := by
  intro X tr
  have low := lower_strict h
  refine ⟨fun cm => ?_, r.trivial low X tr⟩
  have other := low.mirror
  rw [mirror_sub] at other
  apply l.trivial other X tr
  have e := congrArg mirror cm.eq
  rwa [mirror_mul, mirror_mul, mirror_site] at e

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
