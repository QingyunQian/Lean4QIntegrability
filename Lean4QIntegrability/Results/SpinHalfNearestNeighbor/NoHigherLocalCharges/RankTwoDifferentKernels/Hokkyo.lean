module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Applicable
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.BoostSlices
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.FactorSlices
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.RingSlices

/-! The three-site Hokkyo test for rank-two exchange with different null lines. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor XYZZeroField PlanarInPlane

/-- On every ring of eight or more sites, the full three-site Hokkyo test
excludes position-dependent higher solutions for every uniform real field. -/
public theorem satisfies {p : Parameters} (hp : rankTwoDifferentKernels p) :
    HokkyoNonintegrability.Satisfies (periodic.family p) := by
  refine ⟨8, by decide, fun N _ size Q rangeQ comm => ?_⟩
  change Op (Fin 2) (Fin N) at Q
  change Q ∈ Chain.rangeLE (Fin 2) .periodic N 3 at rangeQ
  change ⁅hamiltonian .periodic p N, Q⁆ ∈ Chain.rangeLE (Fin 2) .periodic N 2 at comm
  let T (s : Fin N) (u : Pauli) := endpointTable Q s [u]
  have factors (s : Fin N) : ∃ D : Matrix (Fin 3) (Fin 3) ℂ, ∀ u,
      T s u = couplings p * crossTable u * D ∧
      T (Chain.offset s 1) u = D * crossTable u * couplings p := by
    obtain ⟨D, left, right⟩ := factor_slices hp (T s) (T (Chain.offset s 1)) (fun u v =>
      (extension_rows_of_bounded_commutator (n := 0) size p rangeQ
        (Chain.rangeLE_mono (by decide : 2 ≤ 3) comm) s u v [] rfl).symm)
    exact ⟨D, fun u => ⟨left u, right u⟩⟩
  obtain ⟨c, tables⟩ := ring_slices size hp T factors
  have residual := residual_two_of_tables (by omega) p rangeQ tables
  let d := c / (2 * Complex.I)
  let B := exchangeBoost p (by omega : 3 ≤ N)
  have decomposition : d • B + (Q - d • B) = Q := by abel
  have vanish : d = 0 := scalar_zero_of_boost_commutator (by omega) hp residual (decomposition ▸ comm)
  change Q - d • B ∈ Chain.rangeLE (Fin 2) .periodic N 2 at residual
  change Q ∈ Chain.rangeLE (Fin 2) .periodic N 2
  simpa only [vanish, zero_smul, sub_zero] using residual

/-- The nonempty parameter domain satisfies the complete Hokkyo criterion. -/
public theorem hokkyoClaim :
    Claim periodic HokkyoNonintegrability.criterion rankTwoDifferentKernels := by
  refine ⟨?_, fun _ hp => applicable hp, fun _ hp => satisfies hp⟩
  let p : Parameters := ⟨!![0,1,0; 0,0,1; 0,0,0], 0⟩
  refine ⟨p, rank_two_iff_minor_and_det.mpr ⟨⟨0, 1, 1, 2, by norm_num [p]⟩,
    by norm_num [p, Matrix.det_fin_three]⟩, ?_⟩
  intro same
  have zero : p.J.mulVec ![1,0,0] = 0 := by
    funext a
    fin_cases a <;> norm_num [p, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have contra := congrFun ((same _).mp zero) 1
  norm_num [p, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at contra

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
