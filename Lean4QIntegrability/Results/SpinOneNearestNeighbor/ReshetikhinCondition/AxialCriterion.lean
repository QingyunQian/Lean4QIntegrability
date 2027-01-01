module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Necessity
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Symmetric
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.AxialDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# A necessary and sufficient test on the real axial spin-one model

The symmetric representative is obtained by splitting the on-site
potential equally across its neighboring bonds. The two small rings
pin down the difference from every other representative. Reflection
and the local identity then remove that difference.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition
open Gauge

noncomputable section

theorem symmetric_bond (w : Weights) : reverseBond w.bond = w.bond := by
  ext s t
  rw [reverseBond_apply]
  simp only [Weights.bond, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  generalize s 0 = i, s 1 = j, t 0 = k, t 1 = l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;> simp [Weights.act]

theorem shift_iff (A K : Two) (c : ℂ) :
    LocalIdentity (A + c • (1 : Two)) K ↔ LocalIdentity A K := by
  constructor
  · intro h
    have e : (1 : ℂ) • (A + c • (1 : Two)) + (-c) • (1 : Two) = A := by module
    have q := lift_identity h 1 (-c)
    rw [e, one_pow, one_smul] at q
    exact q
  · intro h
    simpa only [one_pow, one_smul] using lift_identity h 1 c

theorem criterion_iff (p : Parameters) (w : Weights) (c : ℂ)
    (h : splitBond p = w.bond + c • (1 : Two)) :
    Satisfies (periodic.family p) ↔ w.Vanish := by
  have symm : reverseBond (splitBond p) = splitBond p := by
    rw [h, map_add, map_smul, map_one, symmetric_bond]
  rw [Gauge.satisfies_iff p (splitBond_generates p) symm, h, ← w.exists_witness_iff]
  exact exists_congr fun K => shift_iff _ K _

theorem split_unit (p : Parameters) {a b c d e : ℝ}
    (hK : p.K = axialExchange a b c d e) (hv : onlyV5 p) :
    splitBond p = (weights a b c d e (p.v 4)).bond +
      (-2 * (c : ℂ) - (p.v 4 : ℂ) / 2) • (1 : Two) := by
  have hs : scaledAxial p 1 a b c d e (p.v 4) := by
    refine ⟨by simpa using hK, by simp, hv⟩
  simpa using standard p hs

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
