module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable.StrictPart
import Mathlib.Tactic.FinCases

/-! Out-of-scope (`not_applicable`) proofs for the three periodic symmetric rank-one (Ising)
subdomains of `SpinHalfNearestNeighbor` under `HokkyoNonintegrability`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable

open Lean4QIntegrability.SpinHalfNearestNeighbor

public theorem periodicIsingLongitudinalHokkyo :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.isingLongitudinal where
  nonempty := ⟨⟨ezOuter, ![0, 0, 1]⟩, ezOuter_isSymm, ezOuter_rank, ![0, 0, 1], by
    funext i; fin_cases i <;>
      simp [ezOuter, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]⟩
  outside _ hp := rankOneSymmetric_not_hokkyo hp.1 hp.2.1

public theorem periodicIsingTransverseHokkyo :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.isingTransverse where
  nonempty := ⟨⟨ezOuter, ![1, 0, 0]⟩, ezOuter_isSymm, ezOuter_rank,
    fun v => by
      simp [ezOuter, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three],
    fun h => by have := congrFun h 0; norm_num at this⟩
  outside _ hp := rankOneSymmetric_not_hokkyo hp.1 hp.2.1

public theorem periodicIsingMixedHokkyo :
    Tasks.SpinHalfNearestNeighbor.HokkyoNonintegrability.periodic.isingMixed where
  nonempty := ⟨⟨ezOuter, ![1, 0, 1]⟩, ezOuter_isSymm, ezOuter_rank,
    by
      rintro ⟨v, hv⟩
      have h0 := congrFun hv 0
      simp [ezOuter, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct] at h0,
    by
      intro hperp
      have h2 := hperp ![0, 0, 1]
      simp [ezOuter, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three] at h2⟩
  outside _ hp := rankOneSymmetric_not_hokkyo hp.1 hp.2.1

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NotApplicable
