module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-! Commuting-bond proofs of `ReshetikhinCondition` (`K = 0`) for periodic `freeSpins` and
`isingLongitudinal` chains in arbitrary spin axes. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond of_commuting)

private theorem site_zero_eq_tensor (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.site M (0 : Fin 2) = Op.tensor ![M, 1] := by
  rw [Op.site]; congr 1; funext i; fin_cases i <;> rfl

public theorem periodicFreeSpinsReshetikhin :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.freeSpins where
  nonempty := ⟨⟨0, 0⟩, rfl⟩
  applicable (p : Parameters) _ :=
    ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      fieldBondDensity p, fieldBondDensity_isBondDensity p⟩
  satisfies (p : Parameters) hp := by
    have hJ : p.J = 0 := hp
    have hb : fieldBondDensity p = Op.tensor ![axisMatrix p.b, 1] := by
      simp [fieldBondDensity, bondDensity, hJ, site_zero_eq_tensor]
    have hcomm : Commute (leftBond (fieldBondDensity p)) (rightBond (fieldBondDensity p)) := by
      rw [hb, leftBond_tensor, rightBond_tensor]
      exact tensor_three_commute (Commute.one_right _) (Commute.one_left _) rfl
    exact of_commuting (fieldBondDensity_isBondDensity p) hcomm

public theorem periodicIsingLongitudinalReshetikhin :
    Tasks.SpinHalfNearestNeighbor.ReshetikhinCondition.periodic.isingLongitudinal where
  nonempty := ⟨⟨ezOuter, ![0, 0, 1]⟩, ezOuter_isSymm, ezOuter_rank, ![0, 0, 1], by
    funext i; fin_cases i <;>
      simp [ezOuter, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]⟩
  applicable (p : Parameters) _ :=
    ⟨le_rfl, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      fieldBondDensity p, fieldBondDensity_isBondDensity p⟩
  satisfies (p : Parameters) hp := by
    obtain ⟨hsymm, hrank, himg⟩ := hp
    have sym : ∀ i j, p.J i j = p.J j i := symmetric_iff_entries.mp hsymm
    have minors := rank_le_one_iff_minors.mp hrank.le
    obtain ⟨i, j, entry⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
    have hdiag : p.J i i ≠ 0 := by
      intro zero
      have e := minors i j i j
      rw [zero, zero_mul, sym j i] at e
      exact entry (mul_self_eq_zero.mp e.symm)
    have pivot (k l : Fin 3) : p.J i i * p.J k l = p.J i l * p.J k i := minors i k i l
    obtain ⟨t, hfield⟩ := (fieldInImage_iff_pivot p hdiag pivot).mp himg
    let c : ℝ := 1 / p.J i i
    let u : Fin 3 → ℝ := fun k => p.J i k
    have hJ (k l : Fin 3) : p.J k l = c * u k * u l := by
      have e := pivot k l
      rw [sym k i] at e
      dsimp [c, u]; field_simp; linear_combination e
    have haxb : axisMatrix p.b = (t : ℂ) • axisMatrix u := by
      ext a b
      simp only [axisMatrix, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : p.b k = t * u k := by rw [hfield k, sym k i]
      simp [hk, mul_assoc]
    have hb : fieldBondDensity p =
        (c : ℂ) • Op.tensor ![axisMatrix u, axisMatrix u] +
        (t : ℂ) • Op.tensor ![axisMatrix u, 1] := by
      dsimp only [fieldBondDensity]
      rw [bondDensity_eq_rankOne hJ, site_zero_eq_tensor, haxb]
      congr 1
      ext s t'
      simp [Op.tensor_apply, Fin.prod_univ_two, mul_assoc]
    have hcomm : Commute (leftBond (fieldBondDensity p)) (rightBond (fieldBondDensity p)) := by
      rw [hb]
      dsimp only [leftBond, rightBond]
      rw [Op.embed_add, Op.embed_add, Op.embed_smul, Op.embed_smul, Op.embed_smul, Op.embed_smul]
      change Commute
        ((c : ℂ) • leftBond (Op.tensor ![axisMatrix u, axisMatrix u]) +
          (t : ℂ) • leftBond (Op.tensor ![axisMatrix u, 1]))
        ((c : ℂ) • rightBond (Op.tensor ![axisMatrix u, axisMatrix u]) +
          (t : ℂ) • rightBond (Op.tensor ![axisMatrix u, 1]))
      rw [leftBond_tensor, leftBond_tensor, rightBond_tensor, rightBond_tensor]
      refine Commute.add_left (Commute.add_right ?_ ?_) (Commute.add_right ?_ ?_)
      · exact ((tensor_three_commute (Commute.one_right _) rfl (Commute.one_left _)).smul_left _).smul_right _
      · exact ((tensor_three_commute (Commute.one_right _) rfl rfl).smul_left _).smul_right _
      · exact ((tensor_three_commute (Commute.one_right _) (Commute.one_left _) (Commute.one_left _)).smul_left _).smul_right _
      · exact ((tensor_three_commute (Commute.one_right _) (Commute.one_left _) rfl).smul_left _).smul_right _
    exact of_commuting (fieldBondDensity_isBondDensity p) hcomm

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily
