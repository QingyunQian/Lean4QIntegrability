module

public import Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition.Commutator
public import Lean4QIntegrability.Core.Blockade.Symmetry
import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Four

/-! A reflected pair of transitions detecting the uncorrected PXP commutator. -/

namespace Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition

open Lean4QIntegrability.ConstrainedReshetikhinCondition
open Blockade

noncomputable section

variable {L : ℕ} [NeZero L]

private def pair (h : 6 ≤ L) : Basis .periodic L := by
  refine ⟨fun i => if i = 0 ∨ i = 2 then 1 else 0, ?_⟩
  intro i _
  rw [offset_one]
  by_cases hi : i = 0 ∨ i = 2
  · right
    rcases hi with rfl | rfl
    · have hn : (1 : Fin L) ≠ 2 := by
        rw [← one_add_one_fin]
        exact (next_ne (by omega) 1).symm
      simp [hn, show L ≠ 1 by omega]
    · have hn : (2 : Fin L) + 1 ≠ 0 := by
        have he := offset_ne (0 : Fin L) (a := 3) (b := 0) (by omega) (by omega) (by decide)
        simpa [offset_succ, offset_zero, one_add_one_fin] using he
      simp [hn, next_ne (by omega : 2 ≤ L)]
  · left
    simp [hi]

/-- Compare the transitions from the excitation at zero to the occupied pairs
at sites {0, 2} and {0, −2}. -/
public theorem reflected_test (h : 6 ≤ L) (a : ℝ) (ha : a ≠ 0) :
    ∃ x y : Basis .periodic L,
      let Q := ⁅densitySum (show 3 ≤ L by omega) (three 0 a 0),
        commutatorSum (show 3 ≤ L by omega) (three 0 a 0)⁆
      Q (reflectWord L x) (reflectWord L y) ≠ Q x y := by
  let x := pair h
  let y := excitation (show 2 ≤ L by omega) 0
  have hy (i : Fin L) : y.val i = if i = 0 then 1 else 0 := by
    simp [y, excitation, eq_comm]
  have hr : reflectWord L y = y := by
    apply Subtype.ext
    funext i
    change y.val (-i) = y.val i
    simp [hy]
  have hx : ChangesAt 2 x y := by
    constructor
    · intro i hi
      simp [x, pair, hy, hi.symm]
    · simp [x, pair, hy, (zero_ne_two (by omega : 4 ≤ L)).symm]
  have hz : ChangesAt (-2) (reflectWord L x) y := by
    rw [← hr]
    constructor
    · intro i hi
      change x.val (-i) = y.val (-i)
      exact hx.1 _ (fun e => hi (by rw [e, neg_neg]))
    · change x.val (- -2) ≠ y.val (- -2)
      simpa only [neg_neg] using hx.2
  refine ⟨x, y, ?_⟩
  dsimp only
  rw [hr]
  exact (pxp_commutator_ne h a ha x (reflectWord L x) y hx hz hy).symm

end
end Lean4QIntegrability.Results.RydbergBlockade4.ConstrainedReshetikhinCondition
