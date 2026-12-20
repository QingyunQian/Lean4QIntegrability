module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYNormalField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients

/-! A periodic XY chain with a normal field has a conserved charge of exact range three.
Write `h_j` for the exchange on bond `j, j+1`. The charge is `Q = i ∑_j [h_j, h_{j+1}]`.
The exchange commutes with it by the Reshetikhin identity for symmetric exchange matrices.
The field commutes with it by the normal-field identity in `XYNormalField.Field`.
A nonzero two-by-two minor of the exchange gives a nonzero three-site Pauli coefficient,
including when the exchange eigenvalues in the plane coincide or the field vanishes. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor XYZZeroField XXZAxialField
open Results.XXZ.NoHigherLocalCharges.ZeroField (commute_translationSum_lie_bonds)

/-- Unit exchange in the XY plane and a unit field perpendicular to it. -/
private noncomputable def xyWitness : Parameters :=
  ⟨Matrix.diagonal ![1, 1, 0], Pi.single 2 1⟩

private theorem xyWitness_normal : xyNormalField xyWitness := by
  refine ⟨Matrix.isSymm_diagonal _, rank_two_iff_minor_and_det.mpr ⟨?_, ?_⟩, ?_⟩
  · exact ⟨0, 1, 0, 1, by norm_num [xyWitness, Matrix.diagonal]⟩
  · simp [xyWitness, Matrix.det_diagonal, Fin.prod_univ_three]
  · ext i
    fin_cases i <;> simp [xyWitness, Matrix.col, Matrix.diagonal]

/-- At rank two some pair of rows has a nonzero cross product. Its components occur as
coefficients of the three-site strings in the charge density. -/
private theorem nonzero_triple {p : Parameters} (symm : p.J.IsSymm) (rank : p.J.rank = 2) :
    ∃ a e d, triple (couplings p) (couplings p) a e d ≠ 0 := by
  obtain ⟨⟨a, d, k, l, minor⟩, -⟩ := rank_two_iff_minor_and_det.mp rank
  by_contra! zero
  have column : (fun c => couplings p c d) = couplings p d :=
    funext ((couplings_isSymm symm).apply d)
  have van (e : Fin 3) : cross (couplings p a) (couplings p d) e = 0 := by
    simpa only [triple, column] using zero a e d
  have x := van 0
  have y := van 1
  have z := van 2
  simp [cross, couplings, sub_eq_zero] at x y z
  norm_cast at x y z
  apply minor
  fin_cases k <;> fin_cases l <;> first | rfl | assumption | symm; assumption

/-- Subtracting the range-one field leaves the exchange. Its nonzero two-site coefficient
at every size of at least three obstructs any eventual range below two. -/
private theorem interactionRange {p : Parameters} (pos : 0 < p.J.rank) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange (periodic.family p) 2 := by
  refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩, ?_⟩
  rintro t ⟨M, eventually⟩
  by_contra small
  obtain ⟨α, β, ne⟩ := rank_pos_iff_entry.mp pos
  have size : 2 ≤ max M 3 := by omega
  have mem : hamiltonian .periodic p (max M 3) ∈
      Chain.rangeLE (Fin 2) .periodic (max M 3) t := eventually _ size (le_max_left M 3)
  have field := Chain.translationSum_mem_rangeLE (b := .periodic)
    (show 1 ≤ max M 3 by omega) le_rfl (zeeman (fieldVector p))
  have rest := Submodule.sub_mem _ (Chain.rangeLE_mono (by omega : t ≤ 1) mem) field
  rw [hamiltonian_eq p size, add_sub_cancel_right] at rest
  exact exchange_not_mem_range_one (A := couplings p) (Complex.ofReal_ne_zero.mpr ne)
    (le_max_right M 3) rest

/-- The periodic rank-two XY chain with the field in the kernel of the exchange matrix
fails the no-higher-local-charges criterion. Every ring of at least four sites carries
a conserved charge of exact range three, above the interaction range of two. -/
public theorem periodicXYNormalField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.xyNormalField where
  nonempty := ⟨xyWitness, xyWitness_normal⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨max 2 M, le_max_left 2 M, le_max_right 2 M⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies p hp := by
    apply Lean4QIntegrability.NoHigherLocalCharges.not_of_cofinal_charges
      (interactionRange (p := p) (by rw [hp.2.1]; decide)) (by decide : 2 < 3)
    obtain ⟨a, e, d, ne⟩ := nonzero_triple hp.1 hp.2.1
    intro B
    let N := max B 4
    have h₄ : 4 ≤ N := le_max_right B 4
    have h₃ : 3 ≤ N := by omega
    refine ⟨N, show 2 ≤ N by omega, le_max_left B 4,
      Chain.translationSum .periodic h₃ (chargeDensity (couplings p)),
      ⟨Chain.translationSum_mem_rangeLE h₃ le_rfl _, ?_⟩, charge_not_mem_range_two ne h₄⟩
    change Commute (hamiltonian .periodic p N) _
    rw [hamiltonian_eq p (by omega)]
    apply Commute.add_left _ (XYNormalField.field_commutes hp h₃)
    rw [translationSum_chargeDensity]
    exact (commute_translationSum_lie_bonds h₄
      (exchange_localIdentity (couplings_isSymm hp.1))).smul_right _

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
