module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Temperley
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Columns
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Alternating Temperley–Lieb operators for the three-state clock

The field is three times the middle-level projector. The interaction is the
sum of the identity and the two opposite clock shifts. Each operator squares
to three times itself and each sandwich is three times the outer operator.
All oriented shift sums commute across a common site.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Clock

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open Columns
open scoped Matrix

noncomputable section

def up : Fin 3 → Fin 3
  | 0 => 1
  | 1 => 2
  | 2 => 0

def down : Fin 3 → Fin 3
  | 0 => 2
  | 1 => 0
  | 2 => 1

def act (a b c : ℂ) {X : Type} [Add X] [SMul ℂ X]
    (f : Fin 3 → Fin 3 → X) (i j : Fin 3) : X :=
  a • f i j + b • f (up i) (down j) + c • f (down i) (up j)

def cycle (a b c : ℂ) : Bond :=
  Matrix.of fun s t =>
    act a b c (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (t 0) (t 1)

def field : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![0, 3, 0]

def site (i : Fin 2) : Bond := Op.site field i

def interaction := cycle 1 1 1

theorem left (a b c : ℂ) (i j k : Fin 3) :
    leftBond (cycle a b c) *ᵥ ket i j k = act a b c (fun u v => ket u v k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  by_cases h : s 2 = k <;> simp [cycle, act, ket_apply, h]

theorem right (a b c : ℂ) (i j k : Fin 3) :
    rightBond (cycle a b c) *ᵥ ket i j k = act a b c (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  by_cases h : s 0 = i <;> simp [cycle, act, ket_apply, h]

theorem commute (a b c x y z : ℂ) :
    Commute (leftBond (cycle a b c)) (rightBond (cycle x y z)) := by
  have h (i j k : Fin 3) :
      (leftBond (cycle a b c) * rightBond (cycle x y z)) *ᵥ ket i j k =
        (rightBond (cycle x y z) * leftBond (cycle a b c)) *ᵥ ket i j k := by
    have inv : up (down j) = down (up j) := by fin_cases j <;> rfl
    simp only [← Matrix.mulVec_mulVec, right, left, act, Matrix.mulVec_add,
      Matrix.mulVec_smul, inv]
    module
  exact triple_ext h

theorem on_pair (i j : Fin 3) :
    interaction *ᵥ pair i j = pair i j + pair (up i) (down j) + pair (down i) (up j) := by
  funext s
  conv_lhs => rw [pair, Matrix.mulVec_single_one, Matrix.col_apply]
  simp [interaction, cycle, act, pair_apply]

theorem site_zero (i j : Fin 3) :
    site 0 *ᵥ pair i j = (![0, 3, 0] i : ℂ) • pair i j := by
  funext s
  conv_lhs => rw [pair, Matrix.mulVec_single_one, Matrix.col_apply]
  by_cases hi : s 0 = i <;> by_cases hj : s 1 = j <;>
    simp [site, field, Op.site, Op.tensor_apply, Fin.prod_univ_two, hi, hj, pair_apply]

theorem site_one (i j : Fin 3) :
    site 1 *ᵥ pair i j = (![0, 3, 0] j : ℂ) • pair i j := by
  funext s
  conv_lhs => rw [pair, Matrix.mulVec_single_one, Matrix.col_apply]
  by_cases hi : s 0 = i <;> by_cases hj : s 1 = j <;>
    simp [site, field, Op.site, Op.tensor_apply, Fin.prod_univ_two, hi, hj, pair_apply]

theorem neighbors (j : Fin 2) : TL.Neighbors (site j) interaction 3 3 := by
  have all_two {P : Fin 2 → Prop} (h₀ : P 0) (h₁ : P 1) : ∀ i, P i := by
    intro i
    fin_cases i <;> assumption
  revert j
  apply all_two <;> constructor <;> apply pair_ext <;>
    apply all_three <;> apply all_three <;>
    simp only [← Matrix.mulVec_mulVec, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_add,
      on_pair, site_zero, site_one, up, down] <;> norm_num <;> module

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Clock
