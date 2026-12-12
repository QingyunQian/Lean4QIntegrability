module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily.Common
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! Proofs that all three periodic symmetric rank-one (Ising) subdomains of
`SpinHalfNearestNeighbor` lie in the scope of `GeneralizedReshetikhinCondition` yet fail its
condition because their strict two-site interaction `c (S ⊗ S)` commutes across adjacent bonds. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily

public theorem periodicIsingLongitudinalGeneralizedReshetikhin :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.isingLongitudinal where
  nonempty := ⟨⟨ezOuter, ![0, 0, 1]⟩, ezOuter_isSymm, ezOuter_rank, ![0, 0, 1], by
    funext i; fin_cases i <;>
      simp [ezOuter, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three]⟩
  applicable _ hp := rankOneSymmetric_applicable_gr hp.1 hp.2.1
  satisfies _ hp := rankOneSymmetric_not_gr hp.1 hp.2.1

public theorem periodicIsingTransverseGeneralizedReshetikhin :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.isingTransverse where
  nonempty := ⟨⟨ezOuter, ![1, 0, 0]⟩, ezOuter_isSymm, ezOuter_rank,
    fun v => by
      simp [ezOuter, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three],
    fun h => by have := congrFun h 0; norm_num at this⟩
  applicable _ hp := rankOneSymmetric_applicable_gr hp.1 hp.2.1
  satisfies _ hp := rankOneSymmetric_not_gr hp.1 hp.2.1

public theorem periodicIsingMixedGeneralizedReshetikhin :
    Tasks.SpinHalfNearestNeighbor.GeneralizedReshetikhinCondition.periodic.isingMixed where
  nonempty := ⟨⟨ezOuter, ![1, 0, 1]⟩, ezOuter_isSymm, ezOuter_rank,
    by
      rintro ⟨v, hv⟩
      have h0 := congrFun hv 0
      simp [ezOuter, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct] at h0,
    by
      intro hperp
      have h2 := hperp ![0, 0, 1]
      simp [ezOuter, Matrix.mulVec, Matrix.vecMulVec_apply, dotProduct, Fin.sum_univ_three] at h2⟩
  applicable _ hp := rankOneSymmetric_applicable_gr hp.1 hp.2.1
  satisfies _ hp := rankOneSymmetric_not_gr hp.1 hp.2.1

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.ReshetikhinFamily
