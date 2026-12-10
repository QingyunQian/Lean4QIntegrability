module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame

open Matrix

/-- Normalize a nonzero real spin axis and retain its positive scale. -/
theorem unit_direction (v : Fin 3 → ℝ) (hv : v ≠ 0) :
    ∃ (u : Fin 3 → ℝ) (r : ℝ), 0 < r ∧ v = r • u ∧ dotProduct u u = 1 := by
  let r := Real.sqrt (dotProduct v v)
  have nonneg : 0 ≤ dotProduct v v := Finset.sum_nonneg fun i _ => mul_self_nonneg (v i)
  have pos : 0 < dotProduct v v := lt_of_le_of_ne nonneg (Ne.symm (dotProduct_self_eq_zero.not.mpr hv))
  have hr : 0 < r := Real.sqrt_pos.mpr pos
  have sq : r ^ 2 = dotProduct v v := Real.sq_sqrt nonneg
  refine ⟨r⁻¹ • v, r, hr, by simp [← mul_smul, hr.ne'], ?_⟩
  rw [smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, ← sq]
  field_simp

/-- A nonzero normal and a field outside its span determine an oriented
orthonormal frame. The first field component is positive. -/
theorem field_frame_of_line (u b : Fin 3 → ℝ) (hu : u ≠ 0) (hb : ∀ t : ℝ, b ≠ t • u) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ), 0 < r ∧ u = r • O.col 2 ∧
      O.transpose * O = 1 ∧ O.col 1 = crossProduct (O.col 2) (O.col 0) ∧
      O.transpose.mulVec b 1 = 0 ∧ 0 < O.transpose.mulVec b 0 := by
  obtain ⟨z, r, hr, ur, zz⟩ := unit_direction u hu
  let t := dotProduct z b
  let w := b - t • z
  have wn : w ≠ 0 := by
    intro h
    have e : b = t • z := sub_eq_zero.mp h
    apply hb (t / r)
    rw [ur, ← mul_smul, div_mul_cancel₀ _ hr.ne', e]
  obtain ⟨x, d, hd, wx, xx⟩ := unit_direction w wn
  have zw : dotProduct z w = 0 := by
    rw [show w = b - t • z from rfl, dotProduct_sub, dotProduct_smul, zz]
    simp [t]
  have zx : dotProduct z x = 0 := by
    rw [wx, dotProduct_smul, smul_eq_mul] at zw
    exact (mul_eq_zero.mp zw).resolve_left hd.ne'
  have xz : dotProduct x z = 0 := by rwa [dotProduct_comm]
  let y := crossProduct z x
  have xy : dotProduct x y = 0 := dot_cross_self z x
  have zy : dotProduct z y = 0 := dot_self_cross z x
  have yx : dotProduct y x = 0 := by rwa [dotProduct_comm]
  have yz : dotProduct y z = 0 := by rwa [dotProduct_comm]
  have yy : dotProduct y y = 1 := by simp [y, cross_dot_cross, zz, xx, zx, xz]
  let rows : Matrix (Fin 3) (Fin 3) ℝ := ![x, y, z]
  let O := rows.transpose
  have ortho : O.transpose * O = 1 := by
    ext a b
    change dotProduct (rows a) (rows b) = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
    fin_cases a <;> fin_cases b <;> simp [rows, xx, xy, xz, yx, yy, yz, zx, zy, zz]
  have be : b = d • x + t • z := sub_eq_iff_eq_add.mp wx
  refine ⟨O, r, hr, ur, ortho, rfl, ?_, ?_⟩
  · change dotProduct y b = 0
    rw [be, dotProduct_add, dotProduct_smul, dotProduct_smul, yx, yz]
    simp
  · change 0 < dotProduct x b
    simpa [be, dotProduct_add, dotProduct_smul, xx, xz] using hd

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
