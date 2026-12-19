module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralPlanarNormalField.Charges
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralPlanarNormalField.Frame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Hierarchy
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinHalfNearestNeighbor

private noncomputable def planarWitness : Parameters :=
  ⟨!![0, 0, 0; 0, 0, 1; 0, 0, 0], 0⟩

private theorem planarWitness_mem : chiralPlanarNormalField planarWitness := by
  refine ⟨?_, ![1, 0, 0], ?_, ?_, ?_, 0, by simp [planarWitness]⟩
  · intro sym
    have e := sym.apply 1 2
    norm_num [planarWitness] at e
  · intro h
    have := congrFun h 0
    norm_num at this
  · funext i
    fin_cases i <;> norm_num [planarWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  · funext i
    fin_cases i <;> norm_num [planarWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Every periodic planar exchange with a common normal and a field along it admits
mutually commuting Hermitian charges of each exact range k ≥ 3 on rings of size N ≥ 2k.
The two mixed bonds may have different coefficients, and the planar block may be singular. -/
public theorem periodicChiralPlanarNormalField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.periodic.chiralPlanarNormalField where
  nonempty := ⟨planarWitness, planarWitness_mem⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨M + 2, Nat.le_add_left 2 M, Nat.le_add_right M 2⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies p hp := by
    obtain ⟨-, n, hn, jn, jtn, c, hb⟩ := hp
    obtain ⟨S, T, P, R, U, q, g, inv, hP, hR, hU, toZ, toX, toY, row, col, field, form⟩ :=
      ChiralPlanarNormalField.exists_normal_frame n c hn jn jtn hb
    apply hierarchy_in_frame p q S T P R U inv hP hR hU toZ toX toY form
    intro N n _ hn large h
    exact ChiralPlanarNormalField.axisCharge_commute_planar hn large h q g row col field

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
