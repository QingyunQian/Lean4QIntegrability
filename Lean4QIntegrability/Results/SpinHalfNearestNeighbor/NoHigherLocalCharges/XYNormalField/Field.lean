module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Mathlib.Tactic.FinCases

/-! For the normal-field XY ring the field can rotate each individual bond density.
The two rotations in the commutator of adjacent bonds cancel when the field lies in the
kernel of the symmetric exchange matrix. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYNormalField

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters xyNormalField)
open XYZZeroField XXZAxialField
open ReshetikhinCondition (leftBond rightBond)
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_embed_of_disjoint embed_lie
  embed_leftBond embed_rightBond translationSum_lie_bonds next next_apply)
open Chain (shift offset)

attribute [local instance] LieRing.ofAssociativeRing

/-- Only the two sites of a bond contribute to its commutator with the total field. -/
private theorem field_lie_bond {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N)
    (f : Op (Fin 2) (Fin 1)) (h : Op (Fin 2) (Fin 2)) :
    ⁅Chain.translationSum .periodic (show 1 ≤ N by omega) f, Op.embed (shift j h₂) h⁆ =
      Op.embed (shift j h₂) ⁅firstSite f + secondSite f, h⁆ := by
  have h₁ : 1 ≤ N := by omega
  have apart : j ≠ offset j 1 := by
    simpa using (shift j h₂).injective.ne (by decide : (0 : Fin 2) ≠ 1)
  simp only [Chain.translationSum, Boundary.starts]
  rw [sum_lie, Finset.sum_eq_add j (offset j 1) apart]
  · rw [← add_lie, ← embed_firstSite h₁ h₂, ← embed_secondSite h₁ h₂, ← Op.embed_add, embed_lie]
  · intro k _ hk
    refine (commute_embed_of_disjoint _ _ (fun a c => ?_) f h).lie_eq
    fin_cases a
    fin_cases c
    · simpa using hk.1
    · simpa using hk.2
  · exact fun h => absurd (Finset.mem_univ _) h
  · exact fun h => absurd (Finset.mem_univ _) h

/-- The coefficients of the rotated three-site density vanish. Each coefficient is a
quadratic polynomial in the exchange entries, linear in the field. The three scalar row
equations of `A β = 0` cancel the contributions from the left and right bonds. -/
private theorem triple_torque {A : Matrix (Fin 3) (Fin 3) ℂ} {β : Fin 3 → ℂ}
    (symm : A.IsSymm) (normal : A.mulVec β = 0) (a e d : Fin 3) :
    triple (Matrix.of (torque β A)) A a e d + triple A (Matrix.of (torque β A)) a e d = 0 := by
  have s₁₀ := symm.apply (0 : Fin 3) 1
  have s₂₀ := symm.apply (0 : Fin 3) 2
  have s₂₁ := symm.apply (1 : Fin 3) 2
  have h₀ := congrFun normal 0
  have h₁ := congrFun normal 1
  have h₂ := congrFun normal 2
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Pi.zero_apply, s₁₀, s₂₀, s₂₁]
    at h₀ h₁ h₂
  fin_cases a <;> fin_cases e <;> fin_cases d <;>
    simp [triple, cross, torque, s₁₀, s₂₀, s₂₁] <;> grobner

private theorem adjacent_torque {A : Matrix (Fin 3) (Fin 3) ℂ} {β : Fin 3 → ℂ}
    (symm : A.IsSymm) (normal : A.mulVec β = 0) :
    ⁅leftBond (exchange (Matrix.of (torque β A))), rightBond (exchange A)⁆ +
      ⁅leftBond (exchange A), rightBond (exchange (Matrix.of (torque β A)))⁆ = 0 := by
  rw [bond_commutator, bond_commutator, ← smul_add]
  simp only [← Finset.sum_add_distrib, ← add_smul, triple_torque symm normal, zero_smul,
    Finset.sum_const_zero, smul_zero]

/-- At `J b = 0`, the total field commutes with the sum of the adjacent bond commutators. -/
public theorem field_commutes {p : Parameters} (hp : xyNormalField p) {N : ℕ} (h₃ : 3 ≤ N) :
    Commute (Chain.translationSum .periodic (show 1 ≤ N by omega) (zeeman (fieldVector p)))
      (Chain.translationSum .periodic h₃ (chargeDensity (couplings p))) := by
  let A := couplings p
  let β := fieldVector p
  have normal : A.mulVec β = 0 := by
    funext i
    change (∑ j, (p.J i j : ℂ) * (p.b j : ℂ)) = 0
    exact_mod_cast congrFun hp.2.2 i
  have h₂ : 2 ≤ N := by omega
  let F := Chain.translationSum .periodic (show 1 ≤ N by omega) (zeeman β)
  let bond (B : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin N) := Op.embed (shift j h₂) (exchange B)
  have rotate (j : Fin N) : ⁅F, bond A j⁆ = (2 * Complex.I) • bond (Matrix.of (torque β A)) j := by
    rw [field_lie_bond h₂ j (zeeman β) (exchange A), zeeman_commutator, Op.embed_smul]
    rfl
  rw [translationSum_chargeDensity]
  apply Commute.smul_right
  rw [translationSum_lie_bonds h₂ h₃]
  apply Commute.sum_right
  intro j _
  change Commute F ⁅bond A j, bond A (next N j)⁆
  rw [commute_iff_lie_eq, leibniz_lie, rotate, rotate, smul_lie, lie_smul, ← smul_add]
  have cancel := congrArg (Op.embed (shift j h₃)) (adjacent_torque (show A.IsSymm from hp.1.map _) normal)
  simp only [Op.embed_add, embed_lie, embed_leftBond h₂ h₃, embed_rightBond h₂ h₃,
    Op.embed_zero] at cancel
  rw [show ⁅bond (Matrix.of (torque β A)) j, bond A (next N j)⁆ +
      ⁅bond A j, bond (Matrix.of (torque β A)) (next N j)⁆ = 0 from cancel, smul_zero]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYNormalField
