module

public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Rank and eigenvalue tests in the six independent entries of a symmetric exchange. -/

@[expose] public section

namespace Lean4QIntegrability.SpinOneNearestNeighbor

open SpinHalfNearestNeighbor (rank_three_iff_det_ne_zero rank_le_one_iff_minors det_by_first_row)

variable (p : Parameters)

theorem symmetricBilinear_iff :
    symmetricBilinear p ↔ (∀ i j, p.K i j = p.K j i) ∧ bilinear p := by
  rw [symmetricBilinear, ← Matrix.ext_iff]
  rfl

theorem rankThree_iff_det :
    rankThree p ↔ (∀ i j, p.K i j = p.K j i) ∧ bilinear p ∧
      p.K 0 0 * (p.K 1 1 * p.K 2 2 - p.K 1 2 * p.K 2 1)
      - p.K 0 1 * (p.K 1 0 * p.K 2 2 - p.K 1 2 * p.K 2 0)
      + p.K 0 2 * (p.K 1 0 * p.K 2 1 - p.K 1 1 * p.K 2 0) ≠ 0 := by
  rw [rankThree, symmetricBilinear_iff, and_assoc, rank_three_iff_det_ne_zero, det_by_first_row]
  rfl

/-- The sum of principal two-by-two minors of the symmetric dipole block. -/
noncomputable def secondCoeff : ℝ :=
  p.K 0 0 * p.K 1 1 + p.K 0 0 * p.K 2 2 + p.K 1 1 * p.K 2 2 -
    p.K 0 1 ^ 2 - p.K 0 2 ^ 2 - p.K 1 2 ^ 2

noncomputable def thirdCoeff : ℝ :=
  p.K 0 0 * (p.K 1 1 * p.K 2 2 - p.K 1 2 ^ 2)
    - p.K 0 1 * (p.K 0 1 * p.K 2 2 - p.K 0 2 * p.K 1 2)
    + p.K 0 2 * (p.K 0 1 * p.K 1 2 - p.K 0 2 * p.K 1 1)

private theorem dipole_det (h : ∀ i j, p.K i j = p.K j i) :
    (dipoleBlock p).det = thirdCoeff p := by
  rw [det_by_first_row]
  simp only [dipoleBlock, Matrix.submatrix_apply]
  simp [h 1 0, h 2 0, h 2 1, thirdCoeff]
  ring

private theorem second_zero_of_rank_le_one (h : ∀ i j, p.K i j = p.K j i)
    (r : (dipoleBlock p).rank ≤ 1) : secondCoeff p = 0 := by
  have f := rank_le_one_iff_minors.mp r
  have a := f 0 1 0 1
  have b := f 0 2 0 2
  have c := f 1 2 1 2
  simp [dipoleBlock, h 1 0, h 2 0, h 2 1] at a b c
  unfold secondCoeff
  linear_combination a + b + c

private theorem zero_minors {x y z u v w : ℝ}
    (h : x ^ 2 + y ^ 2 + z ^ 2 + 2 * u ^ 2 + 2 * v ^ 2 + 2 * w ^ 2 = 0) :
    x = 0 ∧ y = 0 ∧ z = 0 ∧ u = 0 ∧ v = 0 ∧ w = 0 := by
  have hx := sq_nonneg x
  have hy := sq_nonneg y
  have hz := sq_nonneg z
  have hu := sq_nonneg u
  have hv := sq_nonneg v
  have hw := sq_nonneg w
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> apply sq_eq_zero_iff.mp <;> linarith

set_option maxHeartbeats 800000 in
-- The six minor identities must cover all 81 choices of four indices.
private theorem rank_le_one_of_second_zero (h : ∀ i j, p.K i j = p.K j i)
    (hd : thirdCoeff p = 0) (hs : secondCoeff p = 0) : (dipoleBlock p).rank ≤ 1 := by
  let a := p.K 0 0
  let b := p.K 0 1
  let c := p.K 0 2
  let d := p.K 1 1
  let e := p.K 1 2
  let f := p.K 2 2
  have allsq : (a * d - b * b) ^ 2 + (a * f - c * c) ^ 2 + (d * f - e * e) ^ 2 +
      2 * (a * e - b * c) ^ 2 + 2 * (b * e - c * d) ^ 2 + 2 * (b * f - c * e) ^ 2 = 0 := by
    calc
      _ = secondCoeff p ^ 2 - 2 * (a + d + f) * thirdCoeff p := by
        unfold secondCoeff thirdCoeff
        dsimp [a, b, c, d, e, f]
        ring
      _ = 0 := by rw [hd, hs]; ring
  obtain ⟨m₁, m₂, m₃, m₄, m₅, m₆⟩ := zero_minors allsq
  dsimp [a, b, c, d, e, f] at m₁ m₂ m₃ m₄ m₅ m₆
  apply rank_le_one_iff_minors.mpr
  intro i j k l
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [dipoleBlock, h 1 0, h 2 0, h 2 1, mul_comm] <;>
    linarith only [m₁, m₂, m₃, m₄, m₅, m₆]

theorem dipole_rank_two (h : ∀ i j, p.K i j = p.K j i) :
    (dipoleBlock p).rank = 2 ↔ thirdCoeff p = 0 ∧ secondCoeff p ≠ 0 := by
  have d := rank_three_iff_det_ne_zero (A := dipoleBlock p)
  rw [dipole_det p h] at d
  have bound : (dipoleBlock p).rank ≤ 3 := (dipoleBlock p).rank_le_card_width
  constructor
  · intro r
    have hd : thirdCoeff p = 0 := by
      by_contra ne
      have := d.mpr ne
      omega
    refine ⟨hd, fun hs => ?_⟩
    have := rank_le_one_of_second_zero p h hd hs
    omega
  · rintro ⟨hd, hs⟩
    have h₁ : ¬ (dipoleBlock p).rank ≤ 1 := fun r => hs (second_zero_of_rank_le_one p h r)
    have h₃ : (dipoleBlock p).rank ≠ 3 := fun r => d.mp r hd
    omega

theorem equalMagnitudeTest_iff (h : ∀ i j, p.K i j = p.K j i) :
    equalMagnitudeTest p ↔
      let t := p.K 0 0 + p.K 1 1 + p.K 2 2
      t = 0 ∨ t ^ 2 = 4 * secondCoeff p := by
  simp only [equalMagnitudeTest, Matrix.trace_fin_three, Matrix.mul_apply, Fin.sum_univ_three]
  simp only [dipoleBlock, Matrix.submatrix_apply,
    show (![0, 1, 2] : Fin 3 → Fin 8) 0 = 0 from rfl,
    show (![0, 1, 2] : Fin 3 → Fin 8) 1 = 1 from rfl,
    show (![0, 1, 2] : Fin 3 → Fin 8) 2 = 2 from rfl,
    h 1 0, h 2 0, h 2 1, secondCoeff]
  apply or_congr_right
  constructor <;> intro ht <;> linarith only [ht]

end Lean4QIntegrability.SpinOneNearestNeighbor
