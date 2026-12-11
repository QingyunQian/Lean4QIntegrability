module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Spectrum

/-! Oriented principal axes for the zero-field XYZ transfer matrix. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open Lean4QIntegrability.SpinHalfNearestNeighbor
open NoHigherLocalCharges.SpinFrame
open Matrix

/-- Select transverse eigenvectors whose eigenvalues have nonzero sum.
This permits opposite eigenvalues elsewhere in the spectrum. -/
private theorem principal_pair {p : Parameters} (symm : symmetricExchange p) (rank : p.J.rank = 3) :
    ∃ (u v : Fin 3 → ℝ) (x y : ℝ), u ⬝ᵥ u = 1 ∧ v ⬝ᵥ v = 1 ∧ u ⬝ᵥ v = 0 ∧
      p.J.mulVec u = x • u ∧ p.J.mulVec v = y • v ∧ x ≠ 0 ∧ y ≠ 0 ∧ x + y ≠ 0 := by
  let herm := Matrix.isHermitian_iff_isSymm.mpr symm
  have det := rank_three_iff_det_ne_zero.mp rank
  have nz (i : Fin 3) : herm.eigenvalues i ≠ 0 := by
    intro hi
    apply det
    rw [herm.det_eq_prod_eigenvalues]
    exact Finset.prod_eq_zero (Finset.mem_univ i) hi
  obtain ⟨i,j,ne,sum⟩ : ∃ i j : Fin 3, i ≠ j ∧ herm.eigenvalues i + herm.eigenvalues j ≠ 0 := by
    by_cases h : herm.eigenvalues 0 + herm.eigenvalues 1 = 0
    · by_cases k : herm.eigenvalues 0 + herm.eigenvalues 2 = 0
      · refine ⟨1,2,by decide,fun l => nz 0 ?_⟩
        linarith
      · exact ⟨0,2,by decide,k⟩
    · exact ⟨0,1,by decide,h⟩
  let U := herm.eigenvectorUnitary
  have dots (a b : Fin 3) : U.val.col a ⬝ᵥ U.val.col b = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b := by
    have e := congrFun (congrFun (Unitary.coe_star_mul_self U) a) b
    simpa [dotProduct, Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Unitary.coe_star, Matrix.col] using e
  refine ⟨U.val.col i, U.val.col j, _, _, by simpa using dots i i,
    by simpa using dots j j, by simpa [ne] using dots i j, ?_, ?_, nz i, nz j, sum⟩
  · simpa [U] using herm.mulVec_eigenvectorBasis i
  · simpa [U] using herm.mulVec_eigenvectorBasis j

/-- Every zero-field XYZ exchange has oriented principal axes in the regular transfer chart. -/
theorem exists_frame (p : Parameters) (hp : xyzZeroField p) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (x y t : ℝ),
      O.transpose * O = 1 ∧ O.col 1 = crossProduct (O.col 2) (O.col 0) ∧
      (coordinates p O).J = Matrix.diagonal ![x,y,t] ∧ (coordinates p O).b = 0 ∧
      x ≠ 0 ∧ y ≠ 0 ∧ t ≠ 0 ∧ x + y ≠ 0 := by
  obtain ⟨u,v,x,y,uu,vv,uv,Ju,Jv,xnz,ynz,sum⟩ := principal_pair hp.1 hp.2.1
  let w := crossProduct u v
  have vu : v ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  have uw : u ⬝ᵥ w = 0 := dot_self_cross _ _
  have vw : v ⬝ᵥ w = 0 := dot_cross_self _ _
  have wu : w ⬝ᵥ u = 0 := by rwa [dotProduct_comm]
  have wv : w ⬝ᵥ v = 0 := by rwa [dotProduct_comm]
  have ww : w ⬝ᵥ w = 1 := by simp [w, cross_dot_cross, uu, vv, uv, vu]
  let rows : Matrix (Fin 3) (Fin 3) ℝ := ![u,v,w]
  let O := rows.transpose
  have orth : O.transpose * O = 1 := by
    ext a b
    change dotProduct (rows a) (rows b) = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
    fin_cases a <;> fin_cases b <;> simp [rows, uu, uv, uw, vu, vv, vw, wu, wv, ww]
  have handed : O.col 1 = crossProduct (O.col 2) (O.col 0) := by
    change v = crossProduct (crossProduct u v) u
    simp [cross_cross_eq_smul_sub_smul, uu, vu]
  let A := O.transpose * p.J * O
  let t := A 2 2
  have entry (i j : Fin 3) : A i j = O.col i ⬝ᵥ p.J.mulVec (O.col j) := by
    dsimp only [A]
    rw [Matrix.mul_assoc]
    rfl
  have col (i j : Fin 3) (z : ℝ) (eigen : p.J.mulVec (O.col j) = z • O.col j) :
      A i j = z * (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    rw [entry, eigen, dotProduct_smul]
    exact congrArg (z * ·) (congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) orth)
  have c₀ (i : Fin 3) := col i 0 x Ju
  have c₁ (i : Fin 3) := col i 1 y Jv
  have sym : A.IsSymm := by
    change (O.transpose * p.J * O).transpose = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose, hp.1, ← Matrix.mul_assoc]
    rfl
  have r₀ : A 0 2 = 0 := (sym.apply 2 0).trans (by simp [c₀])
  have r₁ : A 1 2 = 0 := (sym.apply 2 1).trans (by simp [c₁])
  have diag : A = Matrix.diagonal ![x,y,t] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal, c₀, c₁, r₀, r₁, t]
  have detO : O.det ≠ 0 := by
    intro h
    have e := congrArg Matrix.det orth
    simp [Matrix.det_mul, h] at e
  have tnz : t ≠ 0 := by
    have detA : A.det ≠ 0 := by
      simpa [A, Matrix.det_mul] using mul_ne_zero (mul_ne_zero detO (rank_three_iff_det_ne_zero.mp hp.2.1)) detO
    intro h
    apply detA
    simp [diag, Matrix.det_diagonal, Fin.prod_univ_three, h]
  exact ⟨O,x,y,t,orth,handed,diag,by simp [coordinates, hp.2.2.2],xnz,ynz,tnz,sum⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
