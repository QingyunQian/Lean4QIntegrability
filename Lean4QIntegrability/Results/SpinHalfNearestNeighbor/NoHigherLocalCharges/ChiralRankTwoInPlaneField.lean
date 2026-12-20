module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.CanonicalDrop
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.RealFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients

/-! A rank-two oriented exchange with a common null line and a nonzero in-plane
field has no conserved charge of fixed range above two on sufficiently long
periodic chains. Coefficients of the charge may vary from site to site. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges

open Lean4QIntegrability.SpinHalfNearestNeighbor PlanarInPlane
open XYZZeroField (couplings exchange_not_mem_range_one)
open XXZAxialField (fieldVector zeeman hamiltonian_eq)

/-- Antisymmetric unit exchange in the XY plane with a field along X. -/
private noncomputable def planarWitness : Parameters :=
  ⟨!![0, 1, 0; -1, 0, 0; 0, 0, 0], ![1, 0, 0]⟩

private theorem witness_mem : chiralRankTwoInPlaneField planarWitness := by
  refine ⟨?_, rank_two_iff_minor_and_det.mpr ⟨?_, ?_⟩, ?_, ?_⟩
  · intro h
    have e := h.apply 0 1
    norm_num [planarWitness] at e
  · exact ⟨0, 1, 0, 1, by norm_num [planarWitness]⟩
  · norm_num [planarWitness, Matrix.det_fin_three]
  · have anti : planarWitness.J.transpose = -planarWitness.J := by
      ext i j; fin_cases i <;> fin_cases j <;> norm_num [planarWitness]
    intro v
    simp [anti, Matrix.neg_mulVec]
  · intro h
    have e := congrFun h 1
    norm_num [planarWitness, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e

private theorem two_site_range {p : Parameters} (rank : p.J.rank = 2) :
    Lean4QIntegrability.NoHigherLocalCharges.IsInteractionRange (periodic.family p) 2 := by
  refine ⟨⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩, ?_⟩
  rintro t ⟨M, eventually⟩
  by_contra small
  obtain ⟨a, b, ne⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
  have size : 2 ≤ max M 3 := by omega
  have mem : hamiltonian .periodic p (max M 3) ∈ Chain.rangeLE (Fin 2) .periodic (max M 3) t :=
    eventually _ size (le_max_left M 3)
  have field := Chain.translationSum_mem_rangeLE (b := .periodic)
    (show 1 ≤ max M 3 by omega) le_rfl (zeeman (fieldVector p))
  have rest := Submodule.sub_mem _ (Chain.rangeLE_mono (by omega : t ≤ 1) mem) field
  rw [hamiltonian_eq p size, add_sub_cancel_right] at rest
  exact exchange_not_mem_range_one (A := couplings p) (Complex.ofReal_ne_zero.mpr ne)
    (le_max_right M 3) rest

private theorem range_two_in_frame (p : Parameters) (B : Blockˣ)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0) (hx : p.b 0 ≠ 0)
    (k : ℕ) (hk : 2 ≤ k) : ∀ N, 2 * k + 2 ≤ N → ∀ Q,
    Chain.IsLocalCharge .periodic k (hamiltonian .periodic p N) Q →
      Q ∈ Chain.rangeLE (Fin 2) .periodic N 2 := by
  induction k, hk using Nat.le_induction with
  | base => exact fun N _ Q hQ => hQ.1
  | succ k hk ih =>
    intro N room Q hQ
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    exact ih N (by omega) Q ⟨canonical_drop room p B ex hy hx hQ, hQ.2⟩

/-- The Pauli elimination uses only rank two, a common kernel on the two ends of the
coupling, and a field with nonzero in-plane component. -/
public theorem satisfies_rank_two_common_kernel (p : Parameters) (rank : p.J.rank = 2)
    (common : ∀ v, p.J.mulVec v = 0 ↔ p.J.transpose.mulVec v = 0) (field : p.J.mulVec p.b ≠ 0) :
    Lean4QIntegrability.NoHigherLocalCharges.Satisfies (periodic.family p) := by
  obtain ⟨O, B, orth, hand, ex, hy, hx⟩ := rank_two_canonical_frame p rank common field
  obtain ⟨S, T, inv, form⟩ := SpinFrame.hamiltonian_in_frame p O orth hand
  refine ⟨2, two_site_range rank, fun k hk => ⟨2 * k + 2, fun N _ room Q hQ => ?_⟩⟩
  have charge : Chain.IsLocalCharge .periodic k (hamiltonian .periodic p N) Q := hQ
  have moved := IsingMixed.isLocalCharge_conj inv charge
  rw [form .periodic N] at moved
  have low := range_two_in_frame (SpinFrame.coordinates p O) B ex hy hx k hk.le N room _ moved
  have back := IsingMixed.conj_mem_rangeLE (mul_eq_one_comm.mp inv) low
  have undo : IsingMixed.conj T S (IsingMixed.conj S T Q) = Q :=
    IsingMixed.conj_conj inv (Q : Op (Fin 2) (Fin N))
  rw [undo] at back
  exact back

/-- At every range k above two, every ring of at least 2k+2 sites already
has all its charges of range at most k in the range-two subspace. -/
public theorem periodicChiralRankTwoInPlaneField :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.chiralRankTwoInPlaneField where
  nonempty := ⟨planarWitness, witness_mem⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨max 2 M, le_max_left 2 M, le_max_right 2 M⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies p hp := satisfies_rank_two_common_kernel p hp.2.1 hp.2.2.1 hp.2.2.2

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
