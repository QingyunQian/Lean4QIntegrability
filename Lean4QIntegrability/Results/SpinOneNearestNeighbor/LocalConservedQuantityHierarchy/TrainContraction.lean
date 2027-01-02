module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainShift
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.ContractionFamilies
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Conserved hierarchies for the weighted and signed contractions

The two endpoint tests exchange the roles of the outer contraction
weights. They need only be nonzero. No reflection assumption is used.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
  (splitBond splitBond_generates)
open Lean4QIntegrability.LocalConservedQuantityHierarchy (Satisfies)
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open Contraction (matrix act loop neighbors square oriented_density hyc2_matrix)

theorem contraction_quad (a b c : ℂ) (hac : a * c = 1) (hb : b ^ 2 = 1) :
    Quadratic (matrix a b c) 0 (loop a b c) 1 := by
  have h := neighbors a b c hac hb
  constructor
  · rw [square, zero_smul, zero_add]
  · rw [h.aba, h.bab, one_smul, one_smul, one_smul]
    module

theorem contraction_ladders (a b c d : ℂ) (hac : a * c = 1) (hb : b ^ 2 = 1) :
    Ladders (centered (matrix a b c) d) ∧ Ladders (mirror (centered (matrix a b c) d)) := by
  have ha := left_ne_zero_of_mul_eq_one hac
  have hc := right_ne_zero_of_mul_eq_one hac
  have he : b ≠ 0 := by intro h; simp [h] at hb
  constructor
  · refine ⟨c * b, b * a, b * c, a * b, 1, mul_ne_zero hc he, mul_ne_zero he ha,
      mul_ne_zero he hc, mul_ne_zero ha he, ?_, ?_⟩
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [slice, centered, matrix, act, Contraction.coeff, raise, lower,
          funext_iff, Fin.forall_fin_succ, mul_comm]
  · refine ⟨a * b, b * c, b * a, c * b, 1, mul_ne_zero ha he, mul_ne_zero he hc,
      mul_ne_zero he ha, mul_ne_zero hc he, ?_, ?_⟩
    all_goals
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [slice, mirror, centered, matrix, act, Contraction.coeff, raise, lower,
          funext_iff, Fin.forall_fin_succ, mul_comm]

theorem from_contraction (p : Parameters) {l : ℝ} (hl : l ≠ 0) (a b c : ℂ)
    (hac : a * c = 1) (hb : b ^ 2 = 1) (hr : star (loop a b c) = loop a b c) {H : Bond}
    (h : IsBondDensity (periodic.family p) H)
    (eq : H = (l : ℂ) • (matrix a b c + (-(loop a b c / 9)) • (1 : Bond))) :
    Satisfies (periodic.family p) := by
  obtain ⟨r,s⟩ := contraction_ladders a b c (loop a b c) hac hb
  refine shifted_hierarchy (contraction_quad a b c hac hb) r s p h hl
    (7 * loop a b c / 18) (by simp [hr]) ?_
  rw [eq, centered]
  module

theorem tlq_family (p : Parameters) (hp : tlQ p) : Satisfies (periodic.family p) := by
  obtain ⟨l, q, hl, hq, hK, hv⟩ := hp
  refine from_contraction p hl q (-1) (1 / q) (by simp [hq.ne']) (by norm_num)
    (by simp [loop]) (diagonal_shift p _) (oriented_density p hq.ne' hK hv)

theorem hyc2_family (p : Parameters) (hp : hyc2 p) : Satisfies (periodic.family p) := by
  obtain ⟨l, s, hl, hs, hp⟩ := hp
  have sq : (s : ℂ) ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  refine from_contraction p hl 1 (-(s : ℂ)) 1 (by simp) (by rw [neg_sq, sq])
    (by simp [loop]) (splitBond_generates p) ?_
  have eq : weights (-1 / 2) (-s / 2) (1 / 6) (s / 2) 1 0 =
      Weights.mk 0 1 1 0 (-(s : ℂ)) 1 := by
    unfold weights
    push_cast
    congr 1 <;> ring
  rw [standard p hp, eq, hyc2_matrix _ sq, loop, neg_sq, sq]
  push_cast
  module

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
