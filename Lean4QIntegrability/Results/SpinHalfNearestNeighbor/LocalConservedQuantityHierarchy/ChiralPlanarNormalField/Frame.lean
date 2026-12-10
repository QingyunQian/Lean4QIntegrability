module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Frame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OrientedFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame

/-! A common left and right null direction becomes the first spin axis. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralPlanarNormalField

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges
open IsingMixed
open Matrix

/-- Choose a perpendicular unit axis even when the exchange or the field vanishes. -/
private theorem perpendicular_unit (x : Fin 3 → ℝ) :
    ∃ z : Fin 3 → ℝ, z ⬝ᵥ z = 1 ∧ z ⬝ᵥ x = 0 := by
  by_cases h : x 0 = 0
  · exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
      by simp [dotProduct, Fin.sum_univ_three, h]⟩
  let w : Fin 3 → ℝ := ![-x 1, x 0, 0]
  have hw : w ≠ 0 := fun eq => h (congrFun eq 1)
  have wx : w ⬝ᵥ x = 0 := by simp [w, dotProduct, Fin.sum_univ_three, mul_comm]
  obtain ⟨z, r, hr, wr, zz⟩ := SpinFrame.unit_direction w hw
  rw [wr, smul_dotProduct, smul_eq_mul] at wx
  exact ⟨z, zz, (mul_eq_zero.mp wx).resolve_left hr.ne'⟩

private theorem normal_axes (n : Fin 3 → ℝ) (hn : n ≠ 0) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (r : ℝ), 0 < r ∧ n = r • O.col 0 ∧
      O.transpose * O = 1 ∧ O.col 1 = crossProduct (O.col 2) (O.col 0) := by
  obtain ⟨x, r, hr, nx, xx⟩ := SpinFrame.unit_direction n hn
  obtain ⟨z, zz, zx⟩ := perpendicular_unit x
  let y := crossProduct z x
  have xz : x ⬝ᵥ z = 0 := by rwa [dotProduct_comm]
  have zy : z ⬝ᵥ y = 0 := dot_self_cross _ _
  have xy : x ⬝ᵥ y = 0 := dot_cross_self _ _
  have yz : y ⬝ᵥ z = 0 := by rwa [dotProduct_comm]
  have yx : y ⬝ᵥ x = 0 := by rwa [dotProduct_comm]
  have yy : y ⬝ᵥ y = 1 := by simp [y, cross_dot_cross, zz, xx, zx, xz]
  let rows : Matrix (Fin 3) (Fin 3) ℝ := ![x, y, z]
  refine ⟨rows.transpose, r, hr, nx, ?_, rfl⟩
  ext i j
  change rows i ⬝ᵥ rows j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
  fin_cases i <;> fin_cases j <;> simp [rows, xx, xy, xz, yx, yy, yz, zx, zy, zz]

/-- Rotate a directed planar exchange and a parallel field by one on-site similarity.
The four entries of the planar exchange are unrestricted. -/
theorem exists_normal_frame {p : Parameters} (n : Fin 3 → ℝ) (c : ℝ) (hn : n ≠ 0)
    (jn : p.J.mulVec n = 0) (jtn : p.J.transpose.mulVec n = 0) (hb : p.b = c • n) :
    ∃ (S T P R U : Matrix (Fin 2) (Fin 2) ℂ) (q : Parameters) (g : ℝ), S * T = 1 ∧
      P.IsHermitian ∧ R.IsHermitian ∧ U.IsHermitian ∧ S * P * T = Pauli.Z.matrix ∧
      S * R * T = Pauli.X.matrix ∧ S * U * T = Pauli.Y.matrix ∧
      (∀ i, q.J 0 i = 0) ∧ (∀ i, q.J i 0 = 0) ∧ q.b = ![g, 0, 0] ∧
      ∀ N, 2 ≤ N → conj S T (hamiltonian .periodic p N) = hamiltonian .periodic q N := by
  obtain ⟨O, r, hr, nx, orth, hand⟩ := normal_axes n hn
  let q := SpinFrame.coordinates p O
  let g := c * r
  have jx : p.J.mulVec (O.col 0) = 0 := by
    rw [nx, Matrix.mulVec_smul] at jn
    exact (smul_eq_zero.mp jn).resolve_left hr.ne'
  have jtx : p.J.transpose.mulVec (O.col 0) = 0 := by
    rw [nx, Matrix.mulVec_smul] at jtn
    exact (smul_eq_zero.mp jtn).resolve_left hr.ne'
  have entry (i j : Fin 3) : q.J i j = O.col i ⬝ᵥ p.J.mulVec (O.col j) := by
    change (O.transpose * p.J * O) i j = _
    rw [Matrix.mul_assoc]
    rfl
  have row (i : Fin 3) : q.J 0 i = 0 := by
    rw [entry, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, jtx, zero_dotProduct]
  have col (i : Fin 3) : q.J i 0 = 0 := by simp [entry, jx]
  have field : p.b = g • O.col 0 := by rw [hb, nx, smul_smul]
  have qfield : q.b = ![g, 0, 0] := by
    funext i
    change O.col i ⬝ᵥ p.b = _
    rw [field, dotProduct_smul]
    have dots : O.col i ⬝ᵥ O.col 0 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 0 :=
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i 0) orth
    rw [dots]
    fin_cases i <;> norm_num [Matrix.one_apply]
  obtain ⟨S, T, inv, axes, bonds⟩ := SpinFrame.axes_and_bond_in_frame O orth hand
  refine ⟨S, T, _, _, _, q, g, inv, IsingTransverse.spin_isHermitian _,
    IsingTransverse.spin_isHermitian _, IsingTransverse.spin_isHermitian _, axes 2, axes 0,
    axes 1, row, col, qfield, fun N hN => ?_⟩
  have direction : spin p.b = (g : ℂ) • spin (O.col 0) := by
    simp only [field, spin, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul, Finset.smul_sum,
      smul_smul]
  have cfield : S * spin p.b * T = spin q.b := by
    rw [direction, Matrix.mul_smul, Matrix.smul_mul, axes 0, qfield]
    simp [spin, axis, Fin.sum_univ_three]
  change conj S T (hamiltonian .periodic p N) = hamiltonian .periodic (SpinFrame.coordinates p O) N
  simp only [hamiltonian, hN, ↓reduceDIte, field_eq, Chain.translationSum, conj_add, conj_sum,
    conj_embed inv, conj_site inv, bonds p,
    show S * spin p.b * T = spin (SpinFrame.coordinates p O).b from cfield]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralPlanarNormalField
