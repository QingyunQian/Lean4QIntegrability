module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankTwoInPlaneField

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor

/-- Unit exchange in the XY plane and a field along X. -/
private noncomputable def xyWitness : Parameters :=
  ⟨Matrix.diagonal ![1, 1, 0], ![1, 0, 0]⟩

private theorem witness_mem : xyInPlaneComponent xyWitness := by
  refine ⟨Matrix.isSymm_diagonal _, rank_two_iff_minor_and_det.mpr ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, 1, 0, 1, by norm_num [xyWitness, Matrix.diagonal]⟩
  · simp [xyWitness, Matrix.det_diagonal, Fin.prod_univ_three]
  · intro zero
    have entry := congrFun zero 0
    norm_num [xyWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at entry

/-- A symmetric rank-two exchange has a common null line on both ends. If the field
has a nonzero component in the exchange plane, every charge of range at most k
on every ring with N ≥ 2k + 2 sites has range at most two, for k > 2. -/
public theorem periodicXYInPlaneComponent :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.xyInPlaneComponent where
  nonempty := ⟨xyWitness, witness_mem⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨max 2 M, le_max_left 2 M, le_max_right 2 M⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies p hp := satisfies_rank_two_common_kernel p hp.2.1
    (fun _ => by rw [show p.J.transpose = p.J from hp.1]) hp.2.2

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
