module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Periodic.UlsDiagonal
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Yang
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.Dressing
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Uniform field on the Uimin–Lai–Sutherland chain

The exchange commutes with the sum of two copies of any on-site potential.
With the whole potential at the first end of each bond the derivative at
zero gives an exact periodic representative, including the scalar shift.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.RegularTwoParameterRMatrix
open Lean4QIntegrability.ReshetikhinCondition (swapDensity IsBondDensity)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)
open Dressing
open scoped Matrix.Norms.Operator

noncomputable section

namespace ULSField

private theorem pair_eq (s t : Fin 2 → Fin 3) :
    s = t ↔ s 0 = t 0 ∧ s 1 = t 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h₀, h₁⟩
    funext i
    fin_cases i <;> assumption

private theorem field_commute (V : Matrix (Fin 3) (Fin 3) ℂ) :
    Commute (∑ a : Fin 2, Op.site V a) (swapDensity 3) := by
  let rev (s : Fin 2 → Fin 3) := ![s 1, s 0]
  have l (s t : Fin 2 → Fin 3) :
      swapDensity 3 s t = if t = rev s then 1 else 0 := by
    simp [swapDensity, pair_eq, rev, eq_comm]
  have r (s t : Fin 2 → Fin 3) :
      swapDensity 3 s t = if s = rev t then 1 else 0 := by
    simp [swapDensity, pair_eq, rev, and_comm]
  change _ * _ = _ * _
  ext s t
  rw [Matrix.mul_apply, Matrix.mul_apply]
  conv_lhs => simp [r]
  conv_rhs => simp [l]
  simp [rev, Op.site, Op.tensor_apply, Fin.prod_univ_two]
  ring

private def field (p : Parameters) : Bond := Op.site (potential p) 0

private theorem field_hermitian (p : Parameters) : (field p).IsHermitian := by
  have hv : (potential p).IsHermitian := by
    rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
    exact Finset.sum_congr rfl fun a _ => by
      rw [Matrix.conjTranspose_smul, (generator_isHermitian a).eq,
        Complex.star_def, Complex.conj_ofReal]
  rw [Matrix.IsHermitian, field, Op.site, Op.tensor_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> simp [hv.eq]

private theorem generates (p : Parameters) :
    IsBondDensity (periodic.family p) (bondDensity p + field p) := by
  refine ⟨(bondDensity_isHermitian p).add (field_hermitian p), ?_⟩
  intro N _ hN
  change Chain.translationSum .periodic hN (bondDensity p + field p) = hamiltonian .periodic p N
  simp only [field, hamiltonian, dite_eq_left hN, Chain.translationSum, Boundary.starts,
    Op.embed_add, embed_site, Chain.shift_apply, Fin.val_zero, Chain.offset_zero,
    Finset.sum_add_distrib]

private def bare (z : ℂ) : Bond := (1 + (-1 / 3 : ℂ) * z) • yang z
private def tangent : Bond := swapDensity 3 + (-1 / 3 : ℂ) • (1 : Bond)

private theorem solution : Solution bare tangent := yang_solution.shift _

private theorem symmetry (V : Site) : Symmetry bare V := by
  have hc := field_commute V
  rw [Fin.sum_univ_two] at hc
  intro z
  exact ((Commute.one_right _).add_right (hc.smul_right z)).smul_right _

private theorem exchange (p : Parameters) {J : ℝ} (hK : p.K = (J / 2) • blbqExchange 1 1) :
    (J : ℂ) • tangent = bondDensity p := by
  rw [BLBQ.exchange_eq p hK]
  norm_num [tangent]
  module

/-- No restriction on the uniform potential is needed in this construction. -/
public theorem satisfies (p : Parameters) {J : ℝ} (hJ : J ≠ 0)
    (hK : p.K = (J / 2) • blbqExchange 1 1) : Satisfies (periodic.family p) := by
  have hA : ((J : ℂ) • tangent).IsHermitian := by
    rw [exchange p hK]
    exact bondDensity_isHermitian p
  let C := dressed bare J (Complex.I • field p)
  have anchor : density C 0 = bondDensity p + field p := by
    rw [Dressing.density_eq solution J (field p), exchange p hK]
    simp
  refine ⟨1, one_pos, C, fun z _ => analytic solution J _ z, fun z _ => regular solution J _ z,
    fun u _ v _ w _ => braid solution J _ (symmetry (potential p)) u v w,
    fun t _ => hermitian solution J _ (field_hermitian p) hA t, ?_, ?_⟩
  · erw [anchor]
    exact generates p
  · change GeneralizedReshetikhinCondition.strictPart (density C 0) ≠ 0
    rw [anchor, ← exchange p hK]
    refine strict_ne ![1, 0] ![0, 1] (by decide) (by decide) ?_
    have ne : (![1, 0] : Fin 2 → Fin 3) ≠ ![0, 1] := by decide
    simp [tangent, swapDensity, field, Op.site, Op.tensor_apply, Fin.prod_univ_two, hJ, ne]

end ULSField

public theorem periodicULSDiagonal :
    Tasks.SpinOneNearestNeighbor.RegularTwoParameterRMatrix.periodic.ulsDiagonal where
  nonempty := ⟨⟨(1 / 2 : ℝ) • blbqExchange 1 1, 0⟩, 1, one_ne_zero, rfl, fun _ _ _ => rfl⟩
  applicable (p : Parameters) _ := by
    refine ⟨⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      _, ULSField.generates p⟩, ?_⟩
    intro h
    change 2 ≤ 1 at h
    omega
  satisfies (p : Parameters) hp := by
    obtain ⟨J, hJ, hK, -⟩ := hp
    exact ULSField.satisfies p hJ hK

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
