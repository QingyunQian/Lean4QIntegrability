module

public import Lean4QIntegrability.Core.Blockade.SplitLog
public import Lean4QIntegrability.Core.Blockade.SplitRatios
public import Lean4QIntegrability.Core.Blockade.LayerStep
public import Lean4QIntegrability.Core.Blockade.CenteredBridge
import Mathlib.Tactic.Ring

/-! # Local support of a site velocity of the positive split product

Each right logarithmic derivative is the average of two conjugates of
the same flip. The left derivative is its adjoint. Both lie in a
centered bridge algebra whose radius grows by at most two layers. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath NormedSpace
open scoped Matrix.Norms.L2Operator ComplexOrder

variable {L r : ℕ}

/-- A single flip conjugated by a full odd layer and then an even layer
with independent parameters. Either layer can be turned off. -/
def twoLayerFlip (j : Fin L) (u v : ℝ) : Phys .periodic L :=
  let T := exp (u • evenFlips L) * exp (v • oddFlips L)
  T * flip .periodic j * T⁻¹

theorem flip_centered_mem (j : Fin L) :
    flip .periodic j ∈ centeredBridgeAlgebra L (j.val + 1) := by
  by_cases full : L / 2 ≤ j.val + 1
  · rw [centeredBridgeAlgebra_terminal full]
    exact trivial
  rw [centeredBridgeAlgebra_succ (by omega)]
  let p : Fin (2 * j.val + 1) := ⟨2 * j.val, by omega⟩
  have eq : Chain.offset (centeredStart j.pos (j.val + 1)) (p.val + 1) = j := by
    apply Fin.ext
    simp only [centeredStart, p, Chain.offset_val, Nat.zero_add, Nat.mod_add_mod]
    rw [show L - (j.val + 1) + (2 * j.val + 1) = j.val + L by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hm := bridgeAlgebra_flip_mem (by omega : 2 * j.val + 1 + 2 ≤ L)
    (centeredStart j.pos (j.val + 1)) p
  rw [eq] at hm
  exact hm

theorem twoLayerFlip_mem (j : Fin L) (even : Even L) (u v : ℝ) :
    twoLayerFlip j u v ∈ centeredBridgeAlgebra L (j.val + 3) := by
  have h := centeredBridgeAlgebra_conjugate_evenFlips
    (centeredBridgeAlgebra_conjugate_oddFlips (flip_centered_mem j) even v) even u
  simpa only [twoLayerFlip, Matrix.mul_inv_rev, neg_smul, Matrix.exp_neg, mul_assoc] using h

private theorem right_identity (U V F : Phys .periodic L) (hu : IsUnit U) (hv : IsUnit V)
    (uh : IsSelfAdjoint U) (vh : IsSelfAdjoint V) (fh : IsSelfAdjoint F) :
    let D := U * V
    let E := (1 / 2 : ℝ) • (U * F * V)
    (E * star D + D * star E) * (D * star D)⁻¹ =
      (1 / 2 : ℝ) • (U * F * U⁻¹ +
        (U * (V * V)) * F * (U * (V * V))⁻¹) := by
  have vi := Matrix.mul_nonsing_inv V ((isUnit_iff_isUnit_det V).mp hv)
  have ui := Matrix.mul_nonsing_inv U ((isUnit_iff_isUnit_det U).mp hu)
  dsimp only
  simp only [star_mul, star_smul, star_trivial, uh.star_eq, vh.star_eq, fh.star_eq,
    Matrix.mul_inv_rev, add_mul, smul_mul_assoc, mul_smul_comm, smul_add]
  congr 1
  · simp only [← mul_assoc, mul_assoc _ U U⁻¹, ui, mul_one,
      mul_assoc _ V V⁻¹, vi]
  simp only [← mul_assoc, mul_assoc _ U U⁻¹, ui, mul_one]

/-- Right velocity of the marked site. The same expression works for
either parity, including the two-site ring. -/
theorem splitPositiveTerm_right (j : Fin L) (even : Even L) (u : ℝ) :
    splitPositiveTerm j u * (splitPositive (evenFlips L) (oddFlips L) u)⁻¹ =
      (1 / 2 : ℝ) • (twoLayerFlip j (u / 2) 0 + twoLayerFlip j (u / 2) u) := by
  let U := exp ((u / 2) • evenFlips L)
  let V := exp ((u / 2) • oddFlips L)
  have uh : IsSelfAdjoint U :=
    ((evenFlips_hermitian L).smul (IsSelfAdjoint.all (u / 2))).exp.isSelfAdjoint
  have vh : IsSelfAdjoint V :=
    ((oddFlips_hermitian L).smul (IsSelfAdjoint.all (u / 2))).exp.isSelfAdjoint
  have vv : V * V = exp (u • oddFlips L) := by
    unfold V
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← add_smul, add_halves]
  have eq := right_identity U V (flip .periodic j) (Matrix.isUnit_exp _)
    (Matrix.isUnit_exp _) uh vh (flip_hermitian _).isSelfAdjoint
  simp only [splitPositiveTerm, splitProductTerm_eq even, splitPositive, splitProduct,
    twoLayerFlip, zero_smul, exp_zero, mul_one]
  dsimp only at eq
  rw [vv] at eq
  exact eq

/-- The two site velocities are adjoint to one another. -/
theorem splitPositiveTerm_left (j : Fin L) (u : ℝ) :
    (splitPositive (evenFlips L) (oddFlips L) u)⁻¹ * splitPositiveTerm j u =
      star (splitPositiveTerm j u * (splitPositive (evenFlips L) (oddFlips L) u)⁻¹) := by
  rw [star_mul, (splitPositiveTerm_hermitian j u).isSelfAdjoint.star_eq,
    (splitPositive_posDef _ _ _).isHermitian.inv.isSelfAdjoint.star_eq]

theorem splitPositiveTerm_right_mem (j : Fin L) (even : Even L) (u : ℝ) :
    splitPositiveTerm j u * (splitPositive (evenFlips L) (oddFlips L) u)⁻¹ ∈
      centeredBridgeAlgebra L (j.val + 3) := by
  rw [splitPositiveTerm_right j even u, ← Complex.coe_smul]
  exact (centeredBridgeAlgebra L _).smul_mem
    ((centeredBridgeAlgebra L _).add_mem
      (twoLayerFlip_mem j even _ _) (twoLayerFlip_mem j even _ _)) _

theorem splitPositiveTerm_left_mem (j : Fin L) (even : Even L) (u : ℝ) :
    (splitPositive (evenFlips L) (oddFlips L) u)⁻¹ * splitPositiveTerm j u ∈
      centeredBridgeAlgebra L (j.val + 3) := by
  rw [splitPositiveTerm_left]
  exact star_mem (splitPositiveTerm_right_mem j even u)

end
end Lean4QIntegrability.Blockade
