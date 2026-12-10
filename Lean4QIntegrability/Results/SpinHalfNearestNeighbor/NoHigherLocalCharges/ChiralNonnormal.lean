module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.PhysicalTop
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Applicable
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.BoostSlices

/-! The three-site Hokkyo criterion on the nonnormal branch of invertible chiral exchange. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralNonnormal

open Lean4QIntegrability.SpinHalfNearestNeighbor XYZZeroField PlanarInPlane RankTwoDifferentKernels

private theorem commute_scaled_inverse {A B C : Matrix (Fin 3) (Fin 3) ℝ} {d : ℝ} (hd : d ≠ 0)
    (bc : B * C = d • 1) (cb : C * B = d • 1) (h : Commute A B) : Commute A C := by
  apply (smul_right_injective _ hd)
  change d • (A * C) = d • (C * A)
  calc
    d • (A * C) = (C * B) * (A * C) := by rw [cb, Matrix.smul_mul, one_mul]
    _ = C * (A * B) * C := by rw [h.eq]; simp only [Matrix.mul_assoc]
    _ = C * A * (B * C) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [bc, Matrix.mul_smul, mul_one]

/-- At full rank the cofactor detects exactly the failure of real normality. -/
public theorem commute_cofactor_iff (A : Matrix (Fin 3) (Fin 3) ℝ) (hd : A.det ≠ 0) :
    Commute A A.adjugate.transpose ↔ Commute A A.transpose := by
  have bc : A.transpose * A.adjugate.transpose = A.det • 1 := by
    simp [Matrix.adjugate_transpose, Matrix.mul_adjugate]
  have cb : A.adjugate.transpose * A.transpose = A.det • 1 := by
    simp [Matrix.adjugate_transpose, Matrix.adjugate_mul]
  exact ⟨commute_scaled_inverse hd cb bc, commute_scaled_inverse hd bc cb⟩

/-- An invertible nonnormal exchange forces the three-site exclusion for every
uniform field and every periodic ring of length at least eight. -/
public theorem satisfies {p : Parameters} (hd : p.J.det ≠ 0)
    (hn : p.J * p.J.transpose ≠ p.J.transpose * p.J) : HokkyoNonintegrability.Satisfies (periodic.family p) := by
  have obstruction : ¬ Commute p.J p.J.adjugate.transpose := fun h =>
    hn ((commute_cofactor_iff p.J hd).mp h).eq
  refine ⟨8, by decide, fun N _ size Q rangeQ comm => ?_⟩
  change Op (Fin 2) (Fin N) at Q
  change Q ∈ Chain.rangeLE (Fin 2) .periodic N 3 at rangeQ
  change ⁅hamiltonian .periodic p N, Q⁆ ∈ Chain.rangeLE (Fin 2) .periodic N 2 at comm
  obtain ⟨c, tables⟩ := physical_top_tables (n := 1) size (Or.inr hd) rangeQ
    (Chain.rangeLE_mono (by decide : 2 ≤ 3) comm)
  have residual := residual_two_of_tables (by omega) p rangeQ (c := c) (fun s u => tables s [u] rfl)
  let a := c / (2 * Complex.I)
  let B := exchangeBoost p (by omega : 3 ≤ N)
  have decomposition : a • B + (Q - a • B) = Q := by abel
  have zero : a = 0 := scalar_zero_of_cofactor (by omega) obstruction residual (decomposition ▸ comm)
  change Q - a • B ∈ Chain.rangeLE (Fin 2) .periodic N 2 at residual
  change Q ∈ Chain.rangeLE (Fin 2) .periodic N 2
  simpa only [zero, zero_smul, sub_zero] using residual

/-- The nonnormal component of the registered nonaxial chiral domain is
nonempty and satisfies both parts of the Hokkyo criterion. -/
public theorem hokkyoClaim : Claim periodic HokkyoNonintegrability.criterion
    (fun p => chiralFullRankNonaxial p ∧ p.J * p.J.transpose ≠ p.J.transpose * p.J) := by
  refine ⟨?_, fun _ h => applicable_of_det h.1.2.1, fun _ h => satisfies h.1.2.1 h.2⟩
  let p : Parameters := ⟨!![1, 1, 0; 0, 1, 0; 0, 0, 1], 0⟩
  have different : p.J * p.J.transpose ≠ p.J.transpose * p.J := by
    intro eq
    have := congrFun (congrFun eq 0) 0
    norm_num [p, Matrix.mul_apply, Fin.sum_univ_three] at this
  refine ⟨p, ⟨?_, ?_, Or.inl different⟩, different⟩
  · intro symm
    exact different (by rw [show p.J.transpose = p.J from symm])
  · norm_num [p, Matrix.det_fin_three]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralNonnormal
