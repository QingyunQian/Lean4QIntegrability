module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.MotzkinArrows
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# A common scale from one diagonal difference

The noncommuting pairs of matrix units give two scales. Comparing
oppositely oriented hops against the same fifth probe identifies them.
Only its extreme diagonal difference must be nonzero.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
attribute [local instance] LieRing.ofAssociativeRing

theorem fixes (U V : Fin 4 → Site) (test : ∀ i j, Link (arrow i) (U i) (arrow j) (V j))
    (D Y : Site) (ne : D 0 0 ≠ D 2 2) (diag : ∀ i, Link (arrow i) (U i) D Y) :
    ∃ z : ℂ, ∀ i, Scalar (U i - z • arrow i) := by
  choose c hc using fun i => along i (U i) V (test i)
  choose d hd using fun j => along j (V j) U (fun i => (test i j).swap)
  have pair (i j : Fin 4) (nz : ⁅arrow i, arrow j⁆ ≠ 0) : c i = d j := by
    have left := (hc i).lie (arrow j)
    have right := (hd j).lie (arrow i)
    rw [sub_lie, smul_lie, show ⁅U i, arrow j⁆ = ⁅arrow i, V j⁆ from test i j] at left
    rw [sub_lie, smul_lie, ← lie_skew (V j) (arrow i), ← lie_skew (arrow j) (arrow i),
      smul_neg] at right
    have h : (c i - d j) • ⁅arrow i, arrow j⁆ = 0 := by
      rw [sub_smul, ← sub_eq_zero.mp left, neg_inj.mp (sub_eq_zero.mp right), sub_self]
    exact sub_eq_zero.mp ((smul_eq_zero.mp h).resolve_right nz)
  have x : c 3 = c 0 := (pair 3 1 (by
    intro h
    have e := congrFun (congrFun h 2) 0
    simp [Ring.lie_def, arrow] at e)).trans
      (pair 0 1 (by
        intro h
        have e := congrFun (congrFun h 0) 0
        simp [Ring.lie_def, arrow] at e)).symm
  have y : c 2 = c 1 := (pair 2 0 (by
    intro h
    have e := congrFun (congrFun h 0) 2
    simp [Ring.lie_def, arrow] at e)).trans
      (pair 1 0 (by
        intro h
        have e := congrFun (congrFun h 0) 0
        simp [Ring.lie_def, arrow] at e)).symm
  have z : c 0 = c 1 := by
    have e0 := congrFun (congrFun ((diag 0).propagate (hc 0)) 0) 1
    have e1 := congrFun (congrFun ((diag 1).propagate (hc 1)) 1) 0
    have e2 := congrFun (congrFun ((diag 2).propagate (hc 2)) 1) 2
    have e3 := congrFun (congrFun ((diag 3).propagate (hc 3)) 2) 1
    rw [y] at e2
    rw [x] at e3
    simp only [Ring.lie_def, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_three] at e0 e1 e2 e3
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (c 0 - c 1) * (D 0 0 - D 2 2) = 0 by
      linear_combination (norm := (simp [arrow]; ring)) e0 + e1 - e2 - e3)).resolve_right
    exact sub_ne_zero.mpr ne
  refine ⟨c 0, fun i => ?_⟩
  have eq : c i = c 0 := by fin_cases i <;> simp [x, y, z]
  rw [← eq]
  exact hc i

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin
