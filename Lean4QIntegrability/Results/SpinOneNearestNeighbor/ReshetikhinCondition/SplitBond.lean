module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition
public import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Magnetization
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Splitting the potential equally between adjacent bonds

Each end of a directed bond sees half the uniform potential. The two sums of
end contributions coincide on a ring, including the two-site ring.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)
open Results.XXZ.NoHigherLocalCharges.ZeroField (next)

noncomputable section

abbrev Two := Op (Fin 3) (Fin 2)
abbrev Three := Op (Fin 3) (Fin 3)

def splitBond (p : Parameters) : Two :=
  bondDensity p + (1 / 2 : ℂ) • (Op.site (potential p) 0 + Op.site (potential p) 1)

theorem splitBond_generates (p : Parameters) : IsBondDensity (periodic.family p) (splitBond p) := by
  have site (j : Fin 2) : (Op.site (potential p) j).IsHermitian := by
    have hv : (potential p).IsHermitian := by
      rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun a _ => by
        rw [Matrix.conjTranspose_smul, (generator_isHermitian a).eq,
          Complex.star_def, Complex.conj_ofReal]
    rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
    congr 1
    funext i
    by_cases h : i = j <;> simp [h, hv.eq]
  constructor
  · change (splitBond p).IsHermitian
    rw [splitBond, Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      (bondDensity_isHermitian p).eq, ((site 0).add (site 1)).eq]
    simp
  · intro N _ hN
    have reindex : (∑ j : Fin N, Op.site (potential p) (Chain.offset j 1)) =
        ∑ j : Fin N, Op.site (potential p) j :=
      Equiv.sum_comp (next N) (fun j => Op.site (potential p) j)
    change Chain.translationSum .periodic hN (splitBond p) = hamiltonian .periodic p N
    simp only [splitBond, hamiltonian, dite_eq_left hN, Chain.translationSum, Boundary.starts,
      Op.embed_add, Op.embed_smul, embed_site, Chain.shift_apply, Fin.val_zero, Fin.val_one,
      Chain.offset_zero, Finset.sum_add_distrib, ← Finset.smul_sum, reindex]
    module

/-- The same shift is added at each bond. It cancels from both commutators. -/
theorem lift_identity {A K : Two} (h : LocalIdentity A K) (a c : ℂ) :
    LocalIdentity (a • A + c • (1 : Two)) (a ^ 3 • K) := by
  have step (X Y : Three) : ⁅a • X + c • 1, a • Y + c • 1⁆ = a ^ 2 • ⁅X, Y⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  have step' (X Y : Three) :
      ⁅a • X + c • 1 + (a • Y + c • 1), a ^ 2 • ⁅X, Y⁆⁆ =
      a ^ 3 • ⁅X + Y, ⁅X, Y⁆⁆ := by
    generalize ⁅X, Y⁆ = Z
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one]
    module
  unfold LocalIdentity leftBond rightBond at h ⊢
  simp only [Op.embed_add, Op.embed_smul, Op.embed_one, step, step', h, smul_sub]

theorem split_applicable (p : Parameters) : Applicable (periodic.family p) :=
  ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
   splitBond p, splitBond_generates p⟩

theorem split_entry (p : Parameters) (s t : Fin 2 → Fin 3) :
    splitBond p s t = bondCoeff p.K (s 0) (s 1) (t 0) (t 1) + (1 / 2 : ℂ) *
      (siteCoeff p.v (s 0) (t 0) * (if s 1 = t 1 then 1 else 0) +
        (if s 0 = t 0 then 1 else 0) * siteCoeff p.v (s 1) (t 1)) := by
  simp [splitBond, bondDensity, bondCoeff, Matrix.sum_apply, Matrix.smul_apply,
    Op.site, Op.tensor_apply, Fin.prod_univ_two, Matrix.one_apply, potential,
    siteCoeff, spinEntry, mul_assoc, mul_add]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
