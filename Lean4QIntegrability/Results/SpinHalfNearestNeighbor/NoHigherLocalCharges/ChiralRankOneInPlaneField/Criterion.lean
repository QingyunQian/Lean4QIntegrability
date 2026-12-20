module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.Periodic
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.Reduction
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField (couplings exchange_not_mem_range_one)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField (fieldVector zeeman hamiltonian_eq)

/-- Orthogonal left and right exchange axes with a unit field on the left axis. -/
private def witness : Parameters :=
  ⟨Matrix.vecMulVec (![1, 0, 0] : Fin 3 → ℝ) ![0, 0, 1], ![1, 0, 0]⟩

private theorem witness_mem : chiralRankOneInPlaneField witness := by
  refine ⟨?_, ?_, Or.inr ?_⟩
  · intro h
    have e := h.apply 0 2
    norm_num [witness, Matrix.vecMulVec] at e
  · have upper : witness.J.rank ≤ 1 := Matrix.rank_vecMulVec_le _ _
    have lower : 0 < witness.J.rank :=
      rank_pos_iff_entry.mpr ⟨0, 2, by norm_num [witness, Matrix.vecMulVec]⟩
    omega
  · intro h
    have e := congrFun h 2
    norm_num [witness, Matrix.vecMulVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three] at e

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

/-- Successively eliminating each exact top range gives the criterion for every physical
parameter in the domain, including the reflected right-axis-field case. -/
public theorem claim_of_canonical_drop
    (drop : ∀ {N n : ℕ}, 2 * (n + 3) + 3 ≤ N → ∀ c d s t g : ℝ,
      c ^ 2 + d ^ 2 = 1 → 0 < d → s ≠ 0 → ∀ Q,
      Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic (canonical c d s t g) N) Q →
      Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2)) :
    Tasks.SpinHalfNearestNeighbor.NoHigherLocalCharges.periodic.chiralRankOneInPlaneField where
  nonempty := ⟨witness, witness_mem⟩
  applicable p _ :=
    ⟨le_rfl, fun M => ⟨max 2 M, le_max_left 2 M, le_max_right 2 M⟩,
      fun N _ => hamiltonian_isHermitian .periodic p N,
      2, 0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  satisfies p hp := by
    refine ⟨2, interactionRange (p := p) (by rw [hp.2.1]; decide), fun k hk =>
      ⟨2 * k + 3, fun N _ room Q hQ => ?_⟩⟩
    have target (j : ℕ) (hj : 2 ≤ j) : 2 * j + 3 ≤ N → ∀ P,
        Chain.IsLocalCharge .periodic j (hamiltonian .periodic p N) P →
        P ∈ Chain.rangeLE (Fin 2) .periodic N 2 := by
      induction j, hj using Nat.le_induction with
      | base => exact fun _ P charge => charge.1
      | succ j hj ih =>
        intro size P charge
        obtain ⟨n, rfl⟩ : ∃ n, j = n + 2 := ⟨j - 2, by omega⟩
        have lower := range_of_canonical (by omega : 2 ≤ N) (drop size) p hp P charge
        exact ih (by omega) P ⟨lower, charge.2⟩
    exact target k hk.le room Q hQ

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
