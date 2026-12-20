module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Bonds
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Charge
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Torque
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.BoostCharge
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor
open XYZZeroField
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_translationSum_lie_bonds)

private noncomputable def chiralWitness : Parameters :=
  ⟨!![0, -1, 0; 1, 0, 0; 0, 0, 1], ![0, 0, 1]⟩

private theorem chiralWitness_mem : chiralFullRankAxial chiralWitness := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h
    have e := h.apply 0 1
    norm_num [chiralWitness] at e
  · norm_num [chiralWitness, Matrix.det_fin_three]
  · ext i j
    fin_cases i <;> fin_cases j <;> norm_num [chiralWitness, Matrix.mul_apply, Fin.sum_univ_three]
  · funext i
    fin_cases i <;> norm_num [chiralWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The oriented bond commutator gives an exact range-three self-adjoint charge on
each ring of at least four sites, with the full axial field present. -/
public theorem chiralAxialCharge {p : Parameters} (hp : chiralFullRankAxial p) {N : ℕ} (size : 4 ≤ N) :
    ∃ Q : Op (Fin 2) (Fin N), Q.IsHermitian ∧ Chain.IsLocalCharge .periodic 3 (hamiltonian .periodic p N) Q ∧
      Q ∉ Chain.rangeLE (Fin 2) .periodic N 2 := by
  have three : 3 ≤ N := by omega
  have normal : Commute (couplings p) (couplings p).transpose := by
    ext i j
    have h := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) hp.2.2.1
    simpa [couplings, Matrix.mul_apply, Fin.sum_univ_three] using congrArg Complex.ofReal h
  have det : (couplings p).det ≠ 0 := by
    change (Complex.ofRealHom.mapMatrix p.J).det ≠ 0
    rw [← Complex.ofRealHom.map_det]
    exact Complex.ofReal_ne_zero.mpr hp.2.1
  obtain ⟨e, d, ne⟩ := ChiralFullRankAxial.triple_of_det det
  refine ⟨Chain.translationSum .periodic three (chargeDensity (couplings p)),
    Chain.translationSum_isHermitian _ _ (ChiralFullRankAxial.chargeDensity_isHermitian p),
    ⟨Chain.translationSum_mem_rangeLE three le_rfl _, ?_⟩, charge_not_mem_range_two ne size⟩
  rw [XXZAxialField.hamiltonian_eq p (by omega), translationSum_chargeDensity]
  exact ((commute_translationSum_lie_bonds size (ChiralFullRankAxial.normal_localIdentity normal)).add_left
    (XXZAxialField.commute_translationSum_site_lie_bonds three
      (XXZAxialField.commute_zeeman_exchange (ChiralFullRankAxial.torque_eq_zero hp)))).smul_right _

/-- On the full-rank chiral axial domain, the periodic Hamiltonian of range at most two
has a range-three conserved quantity at every sufficiently large size. -/
public theorem periodicChiralFullRankAxial :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.chiralFullRankAxial where
  nonempty := ⟨chiralWitness, chiralWitness_mem⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨M + 2, Nat.le_add_left 2 M, Nat.le_add_right M 2⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies p hp := by
    rintro ⟨r, least, absent⟩
    have bound : Lean4QIntegrability.NoHigherLocalCharges.EventualRange (periodic.family p) 2 :=
      ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
    have small : r ≤ 2 := least.2 bound
    obtain ⟨B, collapse⟩ := absent 3 (by omega)
    obtain ⟨Q, -, conserved, exactRange⟩ := chiralAxialCharge hp (le_max_right B 4)
    have size : 2 ≤ max B 4 := by omega
    exact exactRange (Chain.rangeLE_mono small (collapse (max B 4) size (le_max_left B 4) Q conserved))

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
