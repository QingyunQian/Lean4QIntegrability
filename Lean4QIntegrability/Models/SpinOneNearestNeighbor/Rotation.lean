module

public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! The infinitesimal test for the fixed-axis spin rotations. -/

@[expose] public section

namespace Lean4QIntegrability.SpinOneNearestNeighbor

theorem halfTurn_eq : halfTurn = zRotation Real.pi := by
  simp [halfTurn, zRotation]

theorem thirdTurn_eq : thirdTurn = zRotation (2 * Real.pi / 3) := by
  have angle : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have twice : 2 * (2 * Real.pi / 3) = Real.pi / 3 + Real.pi := by ring
  rw [zRotation, twice, angle, Real.cos_pi_sub, Real.sin_pi_sub, Real.cos_add_pi,
    Real.sin_add_pi, Real.sin_pi_div_three, Real.cos_pi_div_three]
  simp [thirdTurn, neg_div]

theorem fixes_halfTurn_iff (p : Parameters) :
    fixesCoefficients p halfTurn ↔ rotationFixes p Real.pi := by
  rw [halfTurn_eq]
  rfl

theorem fixes_thirdTurn_iff (p : Parameters) :
    fixesCoefficients p thirdTurn ↔ rotationFixes p (2 * Real.pi / 3) := by
  rw [thirdTurn_eq]
  rfl

/-- The generator has angular speeds 1, 1 and 2 in the three ordered planes. -/
noncomputable def zGenerator : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if (i = 1 ∧ j = 0) ∨ (i = 6 ∧ j = 7) then 1
    else if (i = 0 ∧ j = 1) ∨ (i = 7 ∧ j = 6) then -1
    else if i = 5 ∧ j = 3 then 2
    else if i = 3 ∧ j = 5 then -2 else 0

theorem zGenerator_mulVec (v : Fin 8 → ℝ) :
    zGenerator.mulVec v = ![-v 1, v 0, 0, -2 * v 5, 0, 2 * v 3, v 7, -v 6] := by
  funext i
  fin_cases i <;> simp [zGenerator, Matrix.mulVec, dotProduct]

theorem zRotation_mulVec (t : ℝ) (v : Fin 8 → ℝ) :
    (zRotation t).mulVec v =
      ![Real.cos t * v 0 - Real.sin t * v 1, Real.sin t * v 0 + Real.cos t * v 1, v 2,
        Real.cos (2 * t) * v 3 - Real.sin (2 * t) * v 5, v 4,
        Real.sin (2 * t) * v 3 + Real.cos (2 * t) * v 5,
        Real.cos t * v 6 + Real.sin t * v 7, -Real.sin t * v 6 + Real.cos t * v 7] := by
  funext i
  fin_cases i <;>
    simp [zRotation, rotationBlocks, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]

theorem zRotation_transpose (t : ℝ) : (zRotation t).transpose = zRotation (-t) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [zRotation_mulVec]
  funext i
  fin_cases i <;>
    simp [zRotation, rotationBlocks, Matrix.mulVec, dotProduct, Fin.sum_univ_succ, sub_eq_add_neg]

theorem zRotation_mul_transpose (t : ℝ) : zRotation t * (zRotation t).transpose = 1 := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [zRotation_transpose, ← Matrix.mulVec_mulVec, Matrix.one_mulVec, zRotation_mulVec,
    zRotation_mulVec]
  funext i
  fin_cases i <;> simp
  · linear_combination v 0 * Real.cos_sq_add_sin_sq t
  · linear_combination v 1 * Real.cos_sq_add_sin_sq t
  · linear_combination v 3 * Real.cos_sq_add_sin_sq (2 * t)
  · linear_combination v 5 * Real.cos_sq_add_sin_sq (2 * t)
  · linear_combination v 6 * Real.cos_sq_add_sin_sq t
  · linear_combination v 7 * Real.cos_sq_add_sin_sq t

theorem rotationFixes_iff (p : Parameters) (t : ℝ) :
    rotationFixes p t ↔ zRotation t * p.K = p.K * zRotation t ∧ (zRotation t).mulVec p.v = p.v := by
  refine and_congr_left' ?_
  constructor
  · intro h
    have inv := mul_eq_one_comm.mp (zRotation_mul_transpose t)
    rw [← Matrix.mul_one (zRotation t * p.K), ← inv, ← Matrix.mul_assoc, h]
  · intro h
    rw [h, Matrix.mul_assoc, zRotation_mul_transpose, Matrix.mul_one]


/-- The odd parts at two angles separate the angular speeds 1 and 2. -/
theorem zGenerator_eq_rotations :
    zGenerator = zRotation (Real.pi / 4) - zRotation (-(Real.pi / 4)) +
      ((1 - 2 * Real.sin (Real.pi / 4)) / 2) •
        (zRotation (Real.pi / 2) - zRotation (-(Real.pi / 2))) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, zRotation_mulVec,
    zGenerator_mulVec, mul_neg, Real.sin_neg, Real.cos_neg,
    show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    show 2 * (Real.pi / 2) = Real.pi by ring, Real.sin_pi_div_two, Real.sin_pi]
  funext i
  fin_cases i <;> simp <;> ring

/-- Interpolation at the two angular speeds gives the rotation as a polynomial
in the generator, including the identity on the two fixed coordinates. -/
theorem zRotation_eq_polynomial (t : ℝ) :
    zRotation t = 1 + ((8 * Real.sin t - Real.sin (2 * t)) / 6) • zGenerator +
      ((Real.cos (2 * t) - 16 * Real.cos t + 15) / 12) • (zGenerator * zGenerator) +
      ((2 * Real.sin t - Real.sin (2 * t)) / 6) • (zGenerator * (zGenerator * zGenerator)) +
      ((Real.cos (2 * t) - 4 * Real.cos t + 3) / 12) •
        (zGenerator * (zGenerator * (zGenerator * zGenerator))) := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    ← Matrix.mulVec_mulVec, zRotation_mulVec, zGenerator_mulVec]
  funext i
  fin_cases i <;> simp [Matrix.vecHead, Matrix.vecTail] <;> ring

theorem u1_iff_generator (p : Parameters) :
    u1 p ↔ zGenerator.mulVec p.v = 0 ∧ zGenerator * p.K = p.K * zGenerator := by
  constructor
  · intro h
    have hv (t : ℝ) := ((rotationFixes_iff p t).mp (h t)).2
    have hc (t : ℝ) : Commute (zRotation t) p.K := ((rotationFixes_iff p t).mp (h t)).1
    rw [zGenerator_eq_rotations]
    constructor
    · simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, hv, sub_self,
        smul_zero, add_zero]
    · exact ((hc _).sub_left (hc _)).add_left (((hc _).sub_left (hc _)).smul_left _)
  · rintro ⟨hv, hK⟩ t
    have hc : Commute zGenerator p.K := hK
    have h₂ := hc.mul_left hc
    have h₃ := hc.mul_left h₂
    rw [rotationFixes_iff, zRotation_eq_polynomial]
    constructor
    · exact ((((Commute.one_left p.K).add_left (hc.smul_left _)).add_left
        (h₂.smul_left _)).add_left (h₃.smul_left _)).add_left ((hc.mul_left h₃).smul_left _)
    · simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ← Matrix.mulVec_mulVec, hv, Matrix.mulVec_zero, smul_zero, add_zero]

private theorem left_zero {p : Parameters} (h : symmetricBilinear p) (i j : Fin 8) (hi : 3 ≤ i) :
    p.K i j = 0 := h.2 i j (Or.inl hi)

private theorem right_zero {p : Parameters} (h : symmetricBilinear p) (i j : Fin 8) (hj : 3 ≤ j) :
    p.K i j = 0 := h.2 i j (Or.inr hj)

private theorem symm {p : Parameters} (h : symmetricBilinear p) (i j : Fin 8) :
    p.K i j = p.K j i := congrFun (congrFun h.1 i) j

/-- At a half turn, both quadrupoles of angular speed two are fixed. -/
theorem zRotation_pi :
    zRotation Real.pi = Matrix.diagonal ![-1, -1, 1, 1, 1, 1, -1, -1] := by
  apply Matrix.ext_iff_mulVec.mpr
  intro v
  rw [zRotation_mulVec]
  funext i
  rw [Matrix.mulVec_diagonal]
  fin_cases i <;> simp

set_option maxHeartbeats 800000 in
-- The diagonal matrix comparison covers 64 coordinate pairs.
theorem bilinear_pi_iff {p : Parameters} (h : symmetricBilinear p) :
    rotationFixes p Real.pi ↔ p.K 0 2 = 0 ∧ p.K 1 2 = 0 ∧ p.v 0 = 0 ∧ p.v 1 = 0 ∧
      p.v 6 = 0 ∧ p.v 7 = 0 := by
  rw [rotationFixes_iff, zRotation_pi]
  constructor
  · rintro ⟨hK, hv⟩
    have a := congrFun (congrFun hK 0) 2
    have b := congrFun (congrFun hK 1) 2
    have x := congrFun hv 0
    have y := congrFun hv 1
    have u := congrFun hv 6
    have w := congrFun hv 7
    simp [Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.mulVec_diagonal] at a b x y u w
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨a, b, x, y, u, w⟩
    constructor
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.diagonal_mul, Matrix.mul_diagonal, left_zero h, right_zero h,
          symm h 2 0, symm h 2 1, a, b]
    · funext i
      rw [Matrix.mulVec_diagonal]
      fin_cases i <;> simp [x, y, u, w]

private theorem third_turn_fixed {v : Fin 8 → ℝ}
    (hv : (zRotation (2 * Real.pi / 3)).mulVec v = v) :
    v 0 = 0 ∧ v 1 = 0 ∧ v 6 = 0 ∧ v 7 = 0 := by
  let t := 2 * Real.pi / 3
  have hinv : (zRotation (-t)).mulVec v = v := by
    rw [← zRotation_transpose]
    calc
      _ = (zRotation t).transpose.mulVec ((zRotation t).mulVec v) := by
        rw [show (zRotation t).mulVec v = v from hv]
      _ = _ := by
        rw [Matrix.mulVec_mulVec, mul_eq_one_comm.mp (zRotation_mul_transpose t), Matrix.one_mulVec]
  have ct : Real.cos t = -(1 / 2) := by
    rw [show t = Real.pi - Real.pi / 3 by unfold t; ring, Real.cos_pi_sub, Real.cos_pi_div_three]
  change (zRotation t).mulVec v = v at hv
  rw [zRotation_mulVec, ct] at hv
  rw [zRotation_mulVec, Real.cos_neg, Real.sin_neg, ct] at hinv
  refine ⟨?_, ?_, ?_, ?_⟩
  · have a := congrFun hv 0; have b := congrFun hinv 0; simp at a b; linarith
  · have a := congrFun hv 1; have b := congrFun hinv 1; simp at a b; linarith
  · have a := congrFun hv 6; have b := congrFun hinv 6; simp at a b; linarith
  · have a := congrFun hv 7; have b := congrFun hinv 7; simp at a b; linarith

theorem bilinear_third_implies_pi {p : Parameters} (h : symmetricBilinear p)
    (hf : rotationFixes p (2 * Real.pi / 3)) : rotationFixes p Real.pi := by
  obtain ⟨hK, hv⟩ := (rotationFixes_iff _ _).mp hf
  have col : (zRotation (2 * Real.pi / 3)).mulVec (fun a => p.K a 2) = fun a => p.K a 2 := by
    funext i
    change (zRotation _ * p.K) i 2 = _
    rw [hK]
    simp [zRotation, rotationBlocks, Matrix.mul_apply, Fin.sum_univ_eight]
  exact (bilinear_pi_iff h).mpr ⟨(third_turn_fixed col).1, (third_turn_fixed col).2.1,
    third_turn_fixed hv⟩

set_option maxHeartbeats 800000 in
-- The commutator calculation expands two products for each of 64 entries.
theorem bilinear_u1_iff {p : Parameters} (h : symmetricBilinear p) :
    u1 p ↔ rotationFixes p Real.pi ∧ p.K 0 0 = p.K 1 1 ∧ p.K 0 1 = 0 ∧
      p.v 3 = 0 ∧ p.v 5 = 0 := by
  constructor
  · intro hf
    obtain ⟨hv, hK⟩ := (u1_iff_generator p).mp hf
    rw [zGenerator_mulVec] at hv
    have a := congrFun (congrFun hK 0) 1
    have b := congrFun (congrFun hK 0) 0
    have c := congrFun hv 5
    have d := congrFun hv 3
    simp [zGenerator, Matrix.mul_apply, symm h 1 0] at a b c d
    refine ⟨hf _, ?_, ?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨hf, a, b, c, d⟩
    obtain ⟨e, f, x, y, u, w⟩ := (bilinear_pi_iff h).mp hf
    apply (u1_iff_generator p).mpr
    constructor
    · rw [zGenerator_mulVec]
      funext i
      fin_cases i <;> simp [c, d, x, y, u, w]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [zGenerator, Matrix.mul_apply, left_zero h, right_zero h,
          symm h 2 0, symm h 2 1, symm h 1 0, a, b, e, f]

end Lean4QIntegrability.SpinOneNearestNeighbor
