module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Frames
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Probes
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Nearest-neighbor matrix units

For a single matrix unit the tested commutators vanish outside its
row and column. Seven entries then separate it from every other
off-diagonal matrix unit and force all diagonal entries to agree.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
open scoped Matrix
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

def arrow : Fin 4 → Site := ![
  !![0,1,0; 0,0,0; 0,0,0],
  !![0,0,0; 1,0,0; 0,0,0],
  !![0,0,0; 0,0,1; 0,0,0],
  !![0,0,0; 0,0,0; 0,1,0]]

theorem along (i : Fin 4) (U : Site) (V : Fin 4 → Site)
    (test : ∀ j, Link (arrow i) U (arrow j) (V j)) :
    ∃ c : ℂ, Scalar (U - c • arrow i) := by
  have links (j : Fin 4) : ⁅U,arrow j⁆ = ⁅arrow i,V j⁆ := test j
  fin_cases i
  · refine ⟨U 0 1, ?_⟩
    have e02 := congrFun (congrFun (links 1) 1) 2
    have e10 := congrFun (congrFun (links 3) 2) 0
    have e12 := congrFun (congrFun (links 3) 2) 2
    have e20 := congrFun (congrFun (links 2) 1) 0
    have e21 := congrFun (congrFun (links 2) 2) 2
    have ed0 := congrFun (congrFun (links 1) 1) 0
    have ed1 := congrFun (congrFun (links 2) 1) 2
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at e02 e10 e12 e20 e21 ed0 ed1
    apply scalar_of_entries
    · linear_combination (norm := (simp [arrow])) -ed0 + ed1
    · simp [arrow]
    · linear_combination (norm := (simp [arrow])) -e02
    · linear_combination (norm := (simp [arrow])) -e10
    · linear_combination (norm := (simp [arrow])) ed1
    · linear_combination (norm := (simp [arrow])) -e12
    · linear_combination (norm := (simp [arrow])) -e20
    · linear_combination (norm := (simp [arrow])) e21
  · refine ⟨U 1 0, ?_⟩
    have e01 := congrFun (congrFun (links 2) 0) 2
    have e02 := congrFun (congrFun (links 3) 0) 1
    have e12 := congrFun (congrFun (links 3) 2) 2
    have e20 := congrFun (congrFun (links 0) 2) 1
    have e21 := congrFun (congrFun (links 2) 2) 2
    have ed0 := congrFun (congrFun (links 0) 0) 1
    have ed1 := congrFun (congrFun (links 3) 2) 1
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at e01 e02 e12 e20 e21 ed0 ed1
    apply scalar_of_entries
    · linear_combination (norm := (simp [arrow]; ring)) ed0 - ed1
    · linear_combination (norm := (simp [arrow])) e01
    · linear_combination (norm := (simp [arrow])) e02
    · simp [arrow]
    · linear_combination (norm := (simp [arrow])) -ed1
    · linear_combination (norm := (simp [arrow])) -e12
    · linear_combination (norm := (simp [arrow])) e20
    · linear_combination (norm := (simp [arrow])) e21
  · refine ⟨U 1 2, ?_⟩
    have e01 := congrFun (congrFun (links 1) 0) 0
    have e02 := congrFun (congrFun (links 3) 0) 1
    have e10 := congrFun (congrFun (links 3) 2) 0
    have e20 := congrFun (congrFun (links 0) 2) 1
    have e21 := congrFun (congrFun (links 1) 2) 0
    have ed0 := congrFun (congrFun (links 0) 0) 1
    have ed1 := congrFun (congrFun (links 3) 2) 1
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at e01 e02 e10 e20 e21 ed0 ed1
    apply scalar_of_entries
    · linear_combination (norm := (simp [arrow]; ring)) ed0 - ed1
    · linear_combination (norm := (simp [arrow])) e01
    · linear_combination (norm := (simp [arrow])) e02
    · linear_combination (norm := (simp [arrow])) -e10
    · linear_combination (norm := (simp [arrow])) -ed1
    · simp [arrow]
    · linear_combination (norm := (simp [arrow])) e20
    · linear_combination (norm := (simp [arrow])) e21
  · refine ⟨U 2 1, ?_⟩
    have e01 := congrFun (congrFun (links 2) 0) 2
    have e02 := congrFun (congrFun (links 1) 1) 2
    have e10 := congrFun (congrFun (links 0) 0) 0
    have e12 := congrFun (congrFun (links 0) 0) 2
    have e20 := congrFun (congrFun (links 2) 1) 0
    have ed0 := congrFun (congrFun (links 1) 1) 0
    have ed1 := congrFun (congrFun (links 2) 1) 2
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at e01 e02 e10 e12 e20 ed0 ed1
    apply scalar_of_entries
    · linear_combination (norm := (simp [arrow])) -ed0 + ed1
    · linear_combination (norm := (simp [arrow])) e01
    · linear_combination (norm := (simp [arrow])) -e02
    · linear_combination (norm := (simp [arrow])) -e10
    · linear_combination (norm := (simp [arrow])) ed1
    · linear_combination (norm := (simp [arrow])) -e12
    · linear_combination (norm := (simp [arrow])) -e20
    · simp [arrow]

theorem detects (X : Site) (van : ∀ i, ⁅arrow i, X⁆ = 0) : Scalar X := by
  have a : dipole 0 = arrow 0 + arrow 2 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dipole, arrow]
  have b : dipole 1 = arrow 1 + arrow 3 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [dipole, arrow]
  exact dipole_rigid.detects X (by rw [a, add_lie, van, van, zero_add])
    (by rw [b, add_lie, van, van, zero_add])

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin
