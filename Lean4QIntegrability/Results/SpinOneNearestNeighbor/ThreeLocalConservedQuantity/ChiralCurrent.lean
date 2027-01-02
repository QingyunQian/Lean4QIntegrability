module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralEquations
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralSpan
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Module

/-!
# Hermiticity and exact range of the corrected current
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

open Chain (rangeLE rangeLE_mono)

variable {b c a d : ℂ} {f : Site → ℂ} {N : ℕ}

theorem hermK (u : star b = c) : (K b c).IsHermitian := by
  have v : star c = b := by rw [← u, star_star]
  ext s t
  have one (a : Prop) [Decidable a] :
      star (if a then (1 : ℂ) else 0) = if a then 1 else 0 := by split <;> simp
  simp only [Matrix.conjTranspose_apply, K, cycle, Matrix.of_apply, act,
    smul_eq_mul, star_add, star_mul, one, u, v]
  generalize s 0 = i, s 1 = j, t 0 = p, t 1 = q
  fin_cases i <;> fin_cases j <;> fin_cases p <;> fin_cases q <;>
    norm_num [up, down]

theorem hermV (real : ∀ j, star (f j) = f j) (i : Fin 2) : (V f i).IsHermitian := by
  rw [pot]
  ext s t
  by_cases u : s = t
  · subst t
    rw [Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, real]
  · simp [u, Ne.symm u]

theorem total_h {X : Bond} (e : X.IsHermitian) (sz : 2 ≤ N) :
    (total sz X).IsHermitian := by
  simp only [Matrix.IsHermitian, total, Chain.translationSum, Matrix.conjTranspose_sum,
    Op.embed_conjTranspose, e.eq]

theorem current_h (u : star b = c) (real : ∀ j, star (f j) = f j)
    (sa : star a = a) (sd : star d = d) (sz : 2 ≤ N) :
    (current b c f a d sz).IsHermitian := by
  have hk := hermK u
  have hv := hermV real
  have hsq : (K b c * K b c).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hk.eq]
  have fieldH : (h f).IsHermitian := (hv 0).add (hv 1)
  have hm : (symm (h f) (K b c)).IsHermitian := by
    rw [Matrix.IsHermitian, symm, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, fieldH.eq, hk.eq, add_comm]
  apply selfadjoint (total_h (hv 0) sz) (total_h hk sz) (total_h hm sz) _ (total_h hsq sz) sa sd
  · rw [star_mul, u, show star c = b by rw [← u, star_star], mul_comm]
  · exact total_h (hermV (f := fun j => (f j) ^ 2) (by intro i; rw [star_pow, real]) 0) sz

theorem precise (v : Roots f a d) (nd : d ≠ 0) (nb : b ≠ 0) (room : 6 ≤ N) :
    current b c f a d (by omega : 2 ≤ N) ∈ rangeLE Site .periodic N 3 ∧
    current b c f a d (by omega : 2 ≤ N) ∉ rangeLE Site .periodic N 2 := by
  let sz : 2 ≤ N := by omega
  let lo := rangeLE Site .periodic N 2
  have all (X : Bond) : total sz X ∈ lo := Chain.translationSum_mem_rangeLE _ le_rfl _
  have small : ⁅A f sz, ⁅A f sz, B b c sz⁆⁆ ∈ lo := by
    rw [B, field_global f (by omega), field_global f (by omega)]
    exact all _
  have low : current b c f a d sz - ⁅B b c sz, ⁅B b c sz, A f sz⁆⁆ ∈ lo := by
    have e := Submodule.add_mem lo (all (symm (h f) (K b c))) (all (V (fun i => f i ^ 2) 0))
    have g := Submodule.add_mem lo e (all (K b c * K b c))
    have u := Submodule.add_mem lo small (Submodule.smul_mem lo (27 * d) (all (V f 0)))
    have w := Submodule.add_mem lo u (Submodule.smul_mem lo (27 * (b * c)) (all (K b c)))
    have t := Submodule.add_mem lo w (Submodule.smul_mem lo (9 * a) g)
    convert t using 1
    unfold current charge D E F A B
    abel
  obtain ⟨high, notLow⟩ := order_three b c f v nd nb room
  constructor
  · have s := Submodule.add_mem _ (rangeLE_mono (by decide : 2 ≤ 3) low) high
    rwa [sub_add_cancel] at s
  · intro m
    have q := Submodule.sub_mem lo m low
    rw [sub_sub_cancel] at q
    exact notLow q

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
