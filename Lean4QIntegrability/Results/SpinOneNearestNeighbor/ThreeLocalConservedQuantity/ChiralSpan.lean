module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralInside
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# An endpoint matrix element which detects the strict three-site part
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

open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site commute_site_embed)
open Super (front_left back_right tail_right front_push back_push interchange off map_br
  back init shift_left shift_right total comm_total plus_total neg_total zero_total scalar_total)
open Super (front_zero)

open Chain (rangeLE)
open LocalCoordinates (siteBasis siteBasis_unit)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
open Lean4QIntegrability.ReshetikhinCondition (leftBond_apply rightBond_apply)

variable (b c : ℂ) (f : Site → ℂ)

def top := ⁅block b c, ⁅block b c, middle f⁆⁆

theorem entry (j : Site) :
    top b c f ![2, j, 0] ![1, j, 1] = 2 * b ^ 2 * (2 * f j - f (up j) - f (down j)) := by
  have e : top b c f ![2, j, 0] ![1, j, 1] =
      (top b c f *ᵥ ket 1 j 1) ![2, j, 0] := by
    rw [ket, Matrix.mulVec_single_one]; rfl
  rw [e]
  simp only [top, Ring.lie_def, block, K, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.add_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    mark, Clock.left, Clock.right, act, zero_smul, zero_add]
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, ket_apply, ud, du, uu, dd]
  simp [show up 1 = 2 by rfl, show down 1 = 0 by rfl]
  ring

theorem strict {a d : ℂ} (u : Roots f a d) (nd : d ≠ 0) (nb : b ≠ 0)
    {N : ℕ} (room : 6 ≤ N) :
    total (by omega : 3 ≤ N) (top b c f) ∉ rangeLE Site .periodic N 2 := by
  obtain ⟨j, hj⟩ : ∃ j, f j ≠ 0 := by
    by_contra! w
    have z := u.two
    simp only [w, zero_mul, zero_add] at z
    exact nd (by linear_combination z / 3)
  have ctr : f j + f (up j) + f (down j) = 0 := by
    fin_cases j <;> simp [up, down] <;> linear_combination u.center
  have test := entry b c f j
  rw [show 2 * f j - f (up j) - f (down j) = 3 * f j by linear_combination -ctr] at test
  have nz : top b c f ![2, j, 0] ![1, j, 1] ≠ 0 := by
    rw [test]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ nb))
      (mul_ne_zero (by norm_num) hj)
  intro low
  have hd : 0 < 3 := by decide
  let i : Fin N := ⟨0, by omega⟩
  have z := (assemble_lower_iff (siteBasis hd) (siteBasis_unit hd) (k := 2)
    room (fun _ => top b c f)).mp low i
  have s := Results.Relations.ThreeLocalConservedQuantityImpliesGeneralizedReshetikhinCondition.split
    (siteBasis_unit hd) (k := 2) (top b c f) z
  obtain ⟨Y, Z, e⟩ : ∃ Y Z : Bond, top b c f = tail 2 Y + front 1 Z := ⟨_,_, s⟩
  rw [front_left, tail_right] at e
  apply nz
  rw [e, Matrix.add_apply, rightBond_apply, leftBond_apply]
  simp

theorem order_three {a d : ℂ} (u : Roots f a d) (nd : d ≠ 0) (nb : b ≠ 0)
    {N : ℕ} (room : 6 ≤ N) :
    ⁅B b c (by omega : 2 ≤ N), ⁅B b c (by omega : 2 ≤ N), A f (by omega : 2 ≤ N)⁆⁆ ∈
      rangeLE Site .periodic N 3 ∧
    ⁅B b c (by omega : 2 ≤ N), ⁅B b c (by omega : 2 ≤ N), A f (by omega : 2 ≤ N)⁆⁆ ∉
      rangeLE Site .periodic N 2 := by
  rw [second b c f (by omega : 4 ≤ N)]
  exact ⟨Chain.translationSum_mem_rangeLE _ le_rfl _, strict b c f u nd nb room⟩

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
