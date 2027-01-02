module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralGap
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# Dual action on the two nonconstant characters of the middle site
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Clock (cycle act up down)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix
open Super (x xsq fp fm middle mark apply_cycle ud du uu dd cycle_comm)

variable {b c a k : ℂ}

theorem phase_left {f : Site → ℂ} {u v : ℂ}
    (l : ∀ j, f j - f (down j) = f j * u)
    (r : ∀ j, f j - f (up j) = f j * v) :
    ⁅leftBond (K b c), middle f⁆ = leftBond (K (b * u) (c * v)) * middle f := by
  apply Columns.triple_ext
  intro i j n
  have m (j) : f j * u = f j - f (down j) := (l j).symm
  have t (j) : f j * v = f j - f (up j) := (r j).symm
  simp only [Ring.lie_def, K, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, mark, Clock.left, act, zero_smul, zero_add]
  simp only [smul_add, smul_smul, ← mul_assoc, show ∀ j, f j * b * u = (f j - f (down j)) * b by
    intro j; rw [← m]; ring, show ∀ j, f j * c * v = (f j - f (up j)) * c by
    intro j; rw [← t]; ring]
  module

theorem phase_right {f : Site → ℂ} {u v : ℂ}
    (l : ∀ j, f j - f (down j) = f j * u)
    (r : ∀ j, f j - f (up j) = f j * v) :
    ⁅rightBond (K b c), middle f⁆ = rightBond (K (b * v) (c * u)) * middle f := by
  apply Columns.triple_ext
  intro i j n
  simp only [Ring.lie_def, K, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_smul, mark, Clock.right, act, zero_smul, zero_add]
  simp only [smul_add, smul_smul, ← mul_assoc, show ∀ j, f j * b * v = (f j - f (up j)) * b by
    intro j; rw [r]; ring, show ∀ j, f j * c * u = (f j - f (down j)) * c by
    intro j; rw [l]; ring]
  module

def block (b c : ℂ) := leftBond (K b c) + rightBond (K b c)
def product (b c : ℂ) := leftBond (K b c) * rightBond (K b c)

theorem fp_down (j) : fp j - fp (down j) = fp j * p := by
  fin_cases j <;> simp [fp, down, p] <;> ring_nf <;> rw [xsq] <;> ring

theorem fp_up (j) : fp j - fp (up j) = fp j * q := by
  fin_cases j <;> simp [fp, up, q] <;> ring_nf <;> rw [xsq] <;> ring

theorem fm_down (j) : fm j - fm (down j) = fm j * q := by
  fin_cases j <;> simp [fm, down, q] <;> ring_nf <;> rw [xsq] <;> ring

theorem fm_up (j) : fm j - fm (up j) = fm j * p := by
  fin_cases j <;> simp [fm, up, p] <;> ring_nf <;> rw [xsq] <;> ring

theorem fp_cubic (h : Dual b c a k) :
    Reduced (block b c) (product b c) (middle fp) a (b * c) := by
  refine corrected ((pos h).embed _) ((neg h).embed _) ?_ ?_ ?_ ?_ ?_
    (phase_left fp_down fp_up) (phase_right fp_down fp_up)
  · exact Clock.commute _ _ _ _ _ _
  · exact Clock.commute _ _ _ _ _ _
  · exact Clock.commute _ _ _ _ _ _
  · exact (cycle_comm _ _ _ _).map (emb _)
  · exact (cycle_comm _ _ _ _).map (emb _)

theorem fm_cubic (h : Dual b c a k) :
    Reduced (block b c) (product b c) (middle fm) a (b * c) := by
  have t := neg h
  have u : Gap b c a (- -k) (K b c) (K (b * p) (c * q)) := by rw [neg_neg]; exact pos h
  refine corrected (t.embed _) (u.embed _) ?_ ?_ ?_ ?_ ?_
    (phase_left fm_down fm_up) (phase_right fm_down fm_up)
  · exact Clock.commute _ _ _ _ _ _
  · exact Clock.commute _ _ _ _ _ _
  · exact Clock.commute _ _ _ _ _ _
  · exact (cycle_comm _ _ _ _).map (emb _)
  · exact (cycle_comm _ _ _ _).map (emb _)

theorem expansion (f : Site → ℂ) (e : f 0 + f 1 + f 2 = 0) :
    middle f = ((f 0 - x * (f 1 - f 2)) / 2) • middle fp +
      ((f 0 + x * (f 1 - f 2)) / 2) • middle fm := by
  ext s t
  simp only [middle, Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_apply, smul_eq_mul]
  split
  · generalize s 1 = j
    fin_cases j <;> simp [fp, fm] <;> ring_nf <;> rw [xsq] <;> linear_combination e / 2
  · simp

theorem dual_cubic (h : Dual b c a k) (f : Site → ℂ) (e : f 0 + f 1 + f 2 = 0) :
    Reduced (block b c) (product b c) (middle f) a (b * c) := by
  have l := fp_cubic h
  have r := fm_cubic h
  rw [expansion f e]
  unfold Reduced at *
  simp only [lie_add, lie_smul]
  rw [eq_sub_iff_add_eq.mpr l, eq_sub_iff_add_eq.mpr r]
  module

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
