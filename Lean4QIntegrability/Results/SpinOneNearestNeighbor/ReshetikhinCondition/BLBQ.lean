module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.BLBQ
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reshetikhin condition for three periodic bilinear–biquadratic spin-one chains

In the magnetic basis let `P` swap the sites and let `E` be three times the singlet
projector. The ULS, pure biquadratic and TB densities are `2t (B - I/3)` with
`B = P, E, 2E - P` respectively. The scalar shift cancels in the commutators.
We keep it in the identity generating the Hamiltonian at every ring size.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition

open BLBQ
open scoped Matrix

noncomputable section

/-- A scalar shift drops out of both commutators. Scaling the density scales the witness cubically. -/
private theorem affine {B K : Bond} (h : LocalIdentity B K) (a b : ℂ) :
    LocalIdentity (a • B + b • (1 : Bond)) (a ^ 3 • K) := by
  have left (X Y : Triple) (c : ℂ) : ⁅a • X + c • (1 : Triple), Y⁆ = a • ⁅X, Y⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      add_sub_add_right_eq_sub, smul_sub]
  have right (X Y : Triple) (c : ℂ) : ⁅X, a • Y + c • (1 : Triple)⁆ = a • ⁅X, Y⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      add_sub_add_right_eq_sub, smul_sub]
  have scale (X Y : Triple) : ⁅X, a • Y⁆ = a • ⁅X, Y⁆ := by
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
  unfold LocalIdentity leftBond rightBond at h ⊢
  simp only [Op.embed_add, Op.embed_smul, Op.embed_one]
  rw [add_add_add_comm, ← smul_add, ← add_smul, left, left, right, scale, scale, h]
  simp only [pow_succ, pow_zero, one_mul, mul_smul, smul_sub]

/-- Lift a single local identity to every nonzero real scale, including both signs. -/
private theorem claim_of_exchange (x : ℝ) (B K : Bond)
    (hB : ((x : ℂ) + 1) • swapDensity 3 + (1 - (x : ℂ)) • singlet = (2 : ℂ) • B)
    (h : LocalIdentity B K) :
    Claim periodic criterion (fun (p : Parameters) =>
      ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange x 1 ∧ p.v = 0) where
  nonempty := ⟨⟨blbqExchange x 1, 0⟩, 1, one_ne_zero, by simp, rfl⟩
  applicable (p : Parameters) hp := by
    obtain ⟨_, _, _, hv⟩ := hp
    exact ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      bondDensity p, generates p hv⟩
  satisfies (p : Parameters) hp := by
    obtain ⟨t, _, hK, hv⟩ := hp
    refine ⟨bondDensity p, generates p hv, ((t : ℂ) * 2) ^ 3 • K, ?_⟩
    rw [exchange_eq p hK, hB, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    exact affine h _ _

/-- Uimin–Lai–Sutherland. -/
public theorem periodicULS : Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.uls :=
  claim_of_exchange 1 (swapDensity 3) _ (by norm_num) (swap_localIdentity 3)

private theorem left_smul (a : ℂ) (X : Bond) :
    leftBond (a • X) = a • leftBond X := Op.embed_smul _ _ _

private theorem right_smul (a : ℂ) (X : Bond) :
    rightBond (a • X) = a • rightBond X := Op.embed_smul _ _ _

/-- The equal-pair and crossing rules implement the Temperley–Lieb relations at loop value 3. -/
private theorem singlet_identity : LocalIdentity singlet ((2 : ℂ) • singlet) := by
  rw [LocalIdentity, left_smul, right_smul]
  apply columns
  intro i j k
  simp only [Ring.lie_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    leftE, rightE, leftE_same, rightE_same, leftE_cross, rightE_cross]
  module

/-- Pure biquadratic exchange. -/
public theorem periodicPureBiquadratic :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.pureBiquadratic :=
  claim_of_exchange (-1) singlet _ (by norm_num) singlet_identity

/-- For the TB density the mixed terms leave the witness `12E - 2P`.
The singlet on sites 1 and 3 cancels from the final expression. -/
private theorem tb_identity :
    LocalIdentity ((2 : ℂ) • singlet - swapDensity 3)
      ((12 : ℂ) • singlet - (2 : ℂ) • swapDensity 3) := by
  have ls (X Y : Bond) : leftBond (X - Y) = leftBond X - leftBond Y := Op.embed_sub _ _ _
  have rs (X Y : Bond) : rightBond (X - Y) = rightBond X - rightBond Y := Op.embed_sub _ _ _
  simp only [LocalIdentity, ls, rs, left_smul, right_smul]
  apply columns
  intro i j k
  simp only [Ring.lie_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    leftE, rightE, leftE_same, rightE_same, leftE_cross, rightE_cross, leftE₁₃, rightE₁₃,
    leftP, rightP, leftP₁₂, leftP₁₃, leftP₂₃, rightP₁₂, rightP₁₃, rightP₂₃, form_symm]
  module

/-- Takhtajan–Babujian. -/
public theorem periodicTB : Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.tb :=
  claim_of_exchange (-3) ((2 : ℂ) • singlet - swapDensity 3) _ (by norm_num; module) tb_identity

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
