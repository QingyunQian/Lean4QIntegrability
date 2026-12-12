module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.CommutingCoefficients
import Mathlib.LinearAlgebra.Matrix.Notation

/-! The crossed point (-b,-a) transposes an eight-vertex transfer, with
the length-dependent sign of each auxiliary row. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open Matrix PowerSeries
noncomputable section

variable {K : Type*} [CommRing K]

theorem OnCurve.cross {g z A B : K} (h : OnCurve g z A B) : OnCurve g z (-B) (-A) := by
  dsimp [OnCurve] at *
  linear_combination h

private def flip : Matrix Spin Spin K := !![0, 1; -1, 0]

private theorem flip_inverse : -(flip : Matrix Spin Spin K) * flip = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flip, Matrix.mul_apply, Fin.sum_univ_two]

private theorem flip_vertex (g A B : K) (s t : Spin) :
    flip * vertex g A B t s = (-1 : K) • (vertex g (-B) (-A) s t * flip) := by
  ext i j
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [flip, vertex, weights, Weights.matrix, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

private theorem flip_row (g A B : K) (N : ℕ) (s t : Fin N → Spin) :
    flip * row g A B N t s = ((-1 : K) ^ N) • (row g (-B) (-A) N s t * flip) := by
  induction N with
  | zero => simp [row]
  | succ N ih =>
    rw [row, row, ← Matrix.mul_assoc, flip_vertex, Matrix.smul_mul, Matrix.mul_assoc, ih,
      Matrix.mul_smul, ← Matrix.mul_assoc, smul_smul, pow_succ' (-1 : K) N]

theorem transfer_transpose (g A B : K) (N : ℕ) :
    (transfer g A B N).transpose = ((-1 : K) ^ N) • transfer g (-B) (-A) N := by
  ext s t
  have eq := congrArg (fun M : Matrix Spin Spin K => (-flip * M).trace) (flip_row g A B N s t)
  change (-(flip : Matrix Spin Spin K) * (flip * _)).trace =
    (-(flip : Matrix Spin Spin K) * (_ • (_ * flip))).trace at eq
  rw [← Matrix.mul_assoc, flip_inverse, one_mul, Matrix.mul_smul, Matrix.trace_smul,
    ← Matrix.mul_assoc, Matrix.trace_mul_comm, ← Matrix.mul_assoc,
    show (flip : Matrix Spin Spin K) * -flip = 1 from mul_eq_one_comm.mp flip_inverse, one_mul] at eq
  exact eq

private theorem weights_det_ne_zero [IsDomain K] (w : Weights K)
    (pair : w.parallel ^ 2 - w.pairFlip ^ 2 ≠ 0) (hopping : w.straight ^ 2 - w.exchange ^ 2 ≠ 0) :
    w.matrix.det ≠ 0 := by
  let P := w.parallel ^ 2 - w.pairFlip ^ 2
  let H := w.straight ^ 2 - w.exchange ^ 2
  let adj : Weights K := ⟨H * w.parallel, P * w.straight, -(P * w.exchange), -(H * w.pairFlip)⟩
  have eq : w.matrix * adj.matrix = (P * H) • (1 : Matrix Pair Pair K) := by
    ext ⟨i,j⟩ ⟨k,l⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      simp [Weights.matrix, adj, P, H, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring
  intro zero
  have det := congrArg Matrix.det eq
  rw [Matrix.det_mul, zero, zero_mul, Matrix.det_smul, Matrix.det_one, mul_one] at det
  exact (pow_ne_zero _ (mul_ne_zero pair hopping)) det.symm

private theorem mixed_det [IsDomain K] (g a b : K) (ha : a ≠ 0)
    (hb : 1 - b ^ 2 ≠ 0) (hg : 1 - g ^ 2 * b ^ 2 ≠ 0) :
    (intertwiner g 1 0 a b).matrix.det ≠ 0 := by
  apply weights_det_ne_zero
  · have fac : (intertwiner g 1 0 a b).parallel ^ 2 - (intertwiner g 1 0 a b).pairFlip ^ 2 =
        a ^ 2 * (1 - b ^ 2) ^ 2 * (1 - g ^ 2 * b ^ 2) := by dsimp [intertwiner]; ring
    rw [fac]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hb)) hg
  · have fac : (intertwiner g 1 0 a b).straight ^ 2 - (intertwiner g 1 0 a b).exchange ^ 2 =
        a ^ 4 * (1 - g ^ 2 * b ^ 2) ^ 2 * (1 - b ^ 2) := by dsimp [intertwiner]; ring
    rw [fac]
    exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ ha) (pow_ne_zero _ hg)) hb

private theorem crossRegular (g : ℂ) (A B : Series) (ag : constantCoeff A = 1)
    (bg : constantCoeff B = 1) (slope : coeff 1 B ≠ 0) (generic : g ^ 2 ≠ 1) :
    (intertwiner (C (C g)) (C A) (C X) ((PowerSeries.map C) (-X)) ((PowerSeries.map C) (-B))).matrix.det ≠ 0 := by
  let eval : TwoSeries →+* Series := PowerSeries.map constantCoeff
  have recover (S : Series) : eval ((PowerSeries.map C) S) = S := by
    ext k
    simp [eval, coeff_map]
  intro zero
  have eq := congrArg eval zero
  rw [map_zero, RingHom.map_det, mapIntertwiner, recover, recover] at eq
  have eval_C (S : Series) : eval (C S) = C (constantCoeff S) := map_C _ _
  rw [eval_C, constantCoeff_C, eval_C, ag, map_one, eval_C, constantCoeff_X, map_zero] at eq
  apply mixed_det (C g) (-X) (-B) (by simp) _ _ eq
  · intro h
    have slopeEq := congrArg (coeff 1) h
    have e : -(coeff 1 B + coeff 1 B) = 0 := by
      simpa [sq, coeff_one_mul, bg] using slopeEq
    apply slope
    linear_combination -e / 2
  · intro h
    have e : 1 - g ^ 2 = 0 := by simpa [bg] using congrArg constantCoeff h
    exact generic (by linear_combination -e)

private theorem transposeCoeff_commute (g z : ℂ) (A B : Series)
    (leftCurve : OnCurve (C g) (C z) A X) (rightCurve : OnCurve (C g) (C z) B X)
    (A₀ : constantCoeff A = 1) (B₀ : constantCoeff B = 1) (B₁ : coeff 1 B ≠ 0)
    (generic : g ^ 2 ≠ 1) (N m n : ℕ) :
    Commute ((transfer (C g) A X N).map (coeff m)) (((transfer (C g) B X N).map (coeff n)).transpose) := by
  let left : Series →+* TwoSeries := C
  let right : Series →+* TwoSeries := PowerSeries.map C
  have h₁ := OnCurve.map left leftCurve
  have h₂ : OnCurve (left (C g)) (left (C z)) (right (-X)) (right (-B)) := by
    simpa [left, right] using OnCurve.map right rightCurve.cross
  have direct : Commute ((transfer (C g) A X N).map (coeff m))
      ((transfer (C g) (-X) (-B) N).map (coeff n)) := by
    apply extractCommute
    rw [mapTransfer, mapTransfer]
    change Commute (transfer (left (C g)) (left A) (left X) N)
      (transfer (right (C g)) (right (-X)) (right (-B)) N)
    rw [show right (C g) = left (C g) by simp [right, left]]
    exact transfer_commute h₁ h₂ (crossRegular g A B A₀ B₀ B₁ generic) N
  have transpose : ((transfer (C g) B X N).map (coeff n)).transpose =
      ((-1 : ℂ) ^ N) • ((transfer (C g) (-X) (-B) N).map (coeff n)) := by
    ext i j
    have eq := congrArg (fun M : Matrix (Fin N → Spin) (Fin N → Spin) Series => coeff n (M i j))
      (transfer_transpose (C g) B X N)
    have scale : (-1 : Series) ^ N = C ((-1 : ℂ) ^ N) := by simp
    simpa only [Matrix.transpose_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, scale,
      coeff_C_mul] using eq
  rw [transpose]
  exact direct.smul_right _

/-- At real couplings with nonzero axial slope and nondegenerate transverse
normalization, the complex Taylor coefficients commute with every adjoint. -/
theorem transferCoeff_commute_adjoint (g z : ℝ) (generic : g ^ 2 ≠ 1) (axial : z ≠ 0)
    (N m n : ℕ) : Commute (transferCoeff g z N m) (transferCoeff g z N n).conjTranspose := by
  let conjugate : Series →+* Series := PowerSeries.map (starRingEnd ℂ)
  let A := parallelSeries g z
  have rightCurve : OnCurve (C (g : ℂ)) (C (z : ℂ)) (conjugate A) X := by
    simpa [conjugate, A] using OnCurve.map conjugate (spectral_onCurve g z)
  have zero : constantCoeff (conjugate A) = 1 := by
    rw [← coeff_zero_eq_constantCoeff_apply]
    simp [conjugate, coeff_map, coeff_zero_eq_constantCoeff_apply, A, parallelSeries_zero]
  have slope : coeff 1 (conjugate A) ≠ 0 := by
    simp [conjugate, coeff_map, A, parallelSeries_one, axial]
  have direct := transposeCoeff_commute g z A (conjugate A) (spectral_onCurve g z) rightCurve
    (parallelSeries_zero g z) zero slope (by exact_mod_cast generic) N m n
  have reality : conjugate.mapMatrix (transfer (C (g : ℂ)) A X N) =
      transfer (C (g : ℂ)) (conjugate A) X N := by
    rw [mapTransfer]
    simp [conjugate]
  have adj : (transferCoeff g z N n).conjTranspose =
      ((transfer (C (g : ℂ)) (conjugate A) X N).map (coeff n)).transpose := by
    rw [← reality]
    ext i j
    simp [transferCoeff, Matrix.conjTranspose_apply, conjugate, A, coeff_map]
  rw [adj]
  exact direct

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
