module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.Transfer
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.SpectralCurve
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-! Independent formal parameters for two rows yield commuting complex
transfer coefficients of every order, including at the regular point. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open PowerSeries Matrix
noncomputable section

section ScalarMap

variable {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L)

theorem OnCurve.map {g z A B : K} (h : OnCurve g z A B) :
    OnCurve (f g) (f z) (f A) (f B) := by
  simpa [OnCurve, map_ofNat] using congrArg f h

private theorem mapVertex (g A B : K) (s t : Spin) :
    f.mapMatrix (vertex g A B s t) = vertex (f g) (f A) (f B) s t := by
  ext i j
  change f ((weights g A B).matrix (i,s) (j,t)) = _
  simp [vertex, weights, Weights.matrix, apply_ite f]

private theorem mapRow (g A B : K) (N : ℕ) (s t : Fin N → Spin) :
    f.mapMatrix (row g A B N s t) = row (f g) (f A) (f B) N s t := by
  induction N with
  | zero => simp [row]
  | succ N ih => simp only [row, map_mul, mapVertex, ih]

theorem mapTransfer (g A B : K) (N : ℕ) :
    f.mapMatrix (transfer g A B N) = transfer (f g) (f A) (f B) N := by
  ext s t
  change f (row g A B N s t).trace = _
  rw [AddMonoidHom.map_trace]
  exact congrArg Matrix.trace (mapRow f g A B N s t)

theorem mapIntertwiner (g A B a b : K) :
    f.mapMatrix (intertwiner g A B a b).matrix =
      (intertwiner (f g) (f A) (f B) (f a) (f b)).matrix := by
  ext ⟨i,j⟩ ⟨k,l⟩
  simp [intertwiner, Weights.matrix, apply_ite f]

end ScalarMap

abbrev Series := PowerSeries ℂ
abbrev TwoSeries := PowerSeries Series

def transferCoeff (g z : ℂ) (N n : ℕ) : Matrix (Fin N → Spin) (Fin N → Spin) ℂ :=
  (transfer (C g) (parallelSeries g z) X N).map (coeff n)

private theorem extractCommute {ι : Type*} [Fintype ι] [DecidableEq ι] (S T : Matrix ι ι Series)
    (comm : Commute ((C : Series →+* TwoSeries).mapMatrix S)
      ((PowerSeries.map (C : ℂ →+* Series)).mapMatrix T)) (m n : ℕ) :
    Commute (S.map (coeff m)) (T.map (coeff n)) := by
  ext i j
  have eq := congrArg (fun M : Matrix ι ι TwoSeries => coeff m (coeff n (M i j))) comm.eq
  simpa [Matrix.mul_apply, coeff_C_mul, coeff_mul_C] using eq

private theorem doubleRegular (g : ℂ) (A B a b : TwoSeries)
    (zero₁ : constantCoeff (constantCoeff A) = 1) (zero₂ : constantCoeff (constantCoeff B) = 0)
    (zero₃ : constantCoeff (constantCoeff a) = 1) (zero₄ : constantCoeff (constantCoeff b) = 0) :
    (intertwiner (C (C g)) A B a b).matrix.det ≠ 0 := by
  let eval : TwoSeries →+* ℂ := constantCoeff.comp constantCoeff
  intro h
  have eq := congrArg eval h
  rw [map_zero, RingHom.map_det, mapIntertwiner] at eq
  change (intertwiner _ (constantCoeff (constantCoeff A)) (constantCoeff (constantCoeff B))
    (constantCoeff (constantCoeff a)) (constantCoeff (constantCoeff b))).matrix.det = 0 at eq
  rw [zero₁, zero₂, zero₃, zero₄, intertwiner_regular, Matrix.det_one] at eq
  exact one_ne_zero eq

/-- All Taylor coefficients of the periodic eight-vertex transfer commute. -/
theorem transferCoeff_commute (g z : ℂ) (N m n : ℕ) :
    Commute (transferCoeff g z N m) (transferCoeff g z N n) := by
  let left : Series →+* TwoSeries := C
  let right : Series →+* TwoSeries := PowerSeries.map (C : ℂ →+* Series)
  let A := parallelSeries g z
  have hc := spectral_onCurve g z
  have h₁ := OnCurve.map left hc
  have h₂ : OnCurve (left (C g)) (left (C z)) (right A) (right X) := by
    simpa [left, right, A] using OnCurve.map right hc
  apply extractCommute
  rw [mapTransfer, mapTransfer]
  change Commute (transfer (left (C g)) (left A) (left X) N)
    (transfer (right (C g)) (right A) (right X) N)
  have heq : right (C g) = left (C g) := by simp [left, right]
  rw [heq]
  apply transfer_commute h₁ h₂
  apply doubleRegular
  · simp [left, parallelSeries_zero]
  · simp [left]
  · change constantCoeff (constantCoeff (PowerSeries.map C A)) = 1
    rw [← coeff_zero_eq_constantCoeff_apply (PowerSeries.map C A), coeff_map, constantCoeff_C,
      coeff_zero_eq_constantCoeff_apply, parallelSeries_zero]
  · simp [right]

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
