module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Bond
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.NoncommRing
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-! A scalar shift does not affect either commutator. A telescoping field
does not affect the periodic Hamiltonian, even on the two-site ring. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond IsBondDensity LocalIdentity)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField (next)

/-- The two quadratic relations have the same scalar. The difference of the
two cubic words controls the entire double commutator, even for negative q. -/
private theorem hecke_double_commutator {R : Type*} [Ring R] [Algebra ℂ R]
    (A B : R) (z : ℂ) (aa : A * A = z • A) (bb : B * B = z • B)
    (braid : A * B * A - B * A * B = A - B) :
    ⁅A + B, ⁅A, B⁆⁆ = (B + B) - (A + A) := by
  rw [Ring.lie_def, Ring.lie_def]
  calc
    _ = (A * A) * B + B * (A * A) - (B * B) * A - A * (B * B) -
        ((A * B * A - B * A * B) + (A * B * A - B * A * B)) := by noncomm_ring
    _ = _ := by
      rw [aa, bb, braid, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_smul_comm]
      abel

private theorem double {U : Bond} {z : ℂ} (h : Hecke U z) :
    ⁅leftBond U + rightBond U, ⁅leftBond U, rightBond U⁆⁆ =
      (rightBond U + rightBond U) - (leftBond U + leftBond U) := by
  apply hecke_double_commutator _ _ z _ _ h.braid
  · rw [leftBond, ← Op.embed_mul, h.square, Op.embed_smul]
  · rw [rightBond, ← Op.embed_mul, h.square, Op.embed_smul]

private theorem shifted {R : Type*} [Ring R] [Algebra ℂ R] (A B : R) (r s t : ℂ) :
    ⁅r • (A - s • (1 : R)), r • (B - t • (1 : R))⁆ = r • r • ⁅A, B⁆ := by
  simp only [Ring.lie_def, smul_mul_assoc, mul_smul_comm, ← smul_sub]
  congr 2
  simp only [sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
  rw [smul_sub, smul_sub, smul_comm t s (1 : R)]
  abel

private theorem identity_of_hecke {U : Bond} {z : ℂ} (h : Hecke U z) (r s : ℂ) :
    LocalIdentity (r • (U - s • (1 : Bond)))
      ((2 * r ^ 2 : ℂ) • r • (U - s • (1 : Bond))) := by
  have inner : ⁅leftBond (r • (U - s • (1 : Bond))),
      rightBond (r • (U - s • (1 : Bond)))⁆ =
      r • r • ⁅leftBond U, rightBond U⁆ := by
    simp only [leftBond, rightBond, Op.embed_smul, Op.embed_sub, Op.embed_one, shifted]
  rw [LocalIdentity, inner]
  have outer {R : Type} [Ring R] [Algebra ℂ R] (A B C : R) :
      ⁅r • (A - s • (1 : R)) + r • (B - s • (1 : R)), r • r • C⁆ =
        r • r • r • ⁅A + B, C⁆ := by
    rw [← smul_add, Ring.lie_def, Ring.lie_def]
    simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub]
    congr 3
    simp only [add_mul, mul_add, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, mul_one, one_mul]
    abel
  have d := double h
  unfold leftBond rightBond at d ⊢
  simp only [Op.embed_smul, Op.embed_sub, Op.embed_one]
  rw [outer, d]
  module

private theorem site_hermitian {A : Spin.Mat 2} (ha : A.IsHermitian) (i : Fin 2) :
    (Op.site A i).IsHermitian := by
  rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
  congr 1
  funext j
  by_cases h : j = i <;> simp [Function.update, h, ha.eq]

private theorem gauged_isBondDensity (p : Parameters) (g : ℝ) :
    IsBondDensity (periodic.family p) (gauged p g) := by
  constructor
  · have hv : (potential p).IsHermitian := by
      rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Matrix.conjTranspose_smul, (generator_isHermitian i).eq,
          Complex.star_def, Complex.conj_ofReal]
    have hz : (Spin.sz 2).IsHermitian := generator_isHermitian 2
    change (gauged p g).IsHermitian
    simp only [Matrix.IsHermitian, gauged, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, (bondDensity_isHermitian p).eq, (site_hermitian hv _).eq,
      (site_hermitian hz _).eq, Complex.star_def, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
  · intro N _ hN
    change Chain.translationSum .periodic hN (gauged p g) = hamiltonian .periodic p N
    have right (V : Spin.Mat 2) :
        ∑ j : Fin N, Op.site V (Chain.shift j hN (1 : Fin 2)) =
          ∑ j : Fin N, Op.site V j :=
      Equiv.sum_comp (next N) (fun j => Op.site V j)
    have left (V : Spin.Mat 2) (j : Fin N) :
        Op.site V (Chain.shift j hN (0 : Fin 2)) = Op.site V j := by
      rw [Chain.shift_apply, Fin.val_zero, Chain.offset_zero]
    simp only [hamiltonian, dite_eq_left hN, gauged, Chain.translationSum, Boundary.starts,
      Op.embed_add, Op.embed_sub, Op.embed_smul, embed_site, left,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, right,
      sub_self, smul_zero, add_zero]
    rw [← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

/-- The gauged density represents the model and has the explicit witness 2r²h. -/
public theorem satisfies_of_hecke {p : Parameters} {U : Bond} {z : ℂ}
    (g : ℝ) (r s : ℂ) (eq : gauged p g = r • (U - s • (1 : Bond))) (h : Hecke U z) :
    ReshetikhinCondition.criterion.property (periodic.family p) := by
  refine ⟨gauged p g, gauged_isBondDensity p g, (2 * r ^ 2 : ℂ) • gauged p g, ?_⟩
  rw [eq]
  exact identity_of_hecke h r s

public theorem applicable (p : Parameters) :
    ReshetikhinCondition.criterion.applicable (periodic.family p) :=
  ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
    gauged p 0, by simpa using gauged_isBondDensity p 0⟩

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
