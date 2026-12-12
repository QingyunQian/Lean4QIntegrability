module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial.AxisHamiltonian
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OrientedFrame

/-! A real normal nonsymmetric exchange preserves its skew axis. In an
oriented orthonormal frame its transverse block is a complex scalar. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial

open Lean4QIntegrability.SpinHalfNearestNeighbor
open NoHigherLocalCharges.SpinFrame
open scoped Matrix

private theorem transverse_vector (u : Fin 3 → ℝ) (hu : u ≠ 0) :
    ∃ v, ∀ t : ℝ, v ≠ t • u := by
  obtain ⟨i, hi⟩ : ∃ i, u i ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  obtain ⟨j, hj⟩ := exists_ne i
  refine ⟨Pi.single j 1, fun t eq => ?_⟩
  have zero : t * u i = 0 := by simpa [Pi.single_apply, hj.symm] using (congrFun eq i).symm
  have ht := (mul_eq_zero.mp zero).resolve_right hi
  simpa [ht] using congrFun eq j

private theorem rotated_shape (B : Matrix (Fin 3) (Fin 3) ℝ) (v : Fin 3 → ℝ)
    (nonsymm : ¬ B.IsSymm) (normal : B * B.transpose = B.transpose * B)
    (axis : ∀ i, B i 2 = B 2 i) (field : (B - B.transpose).mulVec v = 0) :
    ∃ (x d K b : ℝ), d ≠ 0 ∧ B = (chiralAxis x d K b).J ∧ v = (chiralAxis x d K b).b := by
  let q := B 0 1 - B 1 0
  have nz : q ≠ 0 := by
    intro eq
    have e : B 0 1 = B 1 0 := sub_eq_zero.mp eq
    apply nonsymm
    ext i j
    fin_cases i <;> fin_cases j <;> simp [e, axis]
  have skew : B - B.transpose = !![0,q,0; -q,0,0; 0,0,0] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [q, axis]
  have comm : B * (B - B.transpose) = (B - B.transpose) * B := by rw [mul_sub, sub_mul, normal]
  rw [skew] at comm field
  have entry (i j : Fin 3) := congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i j) comm
  have at00 : -(B 0 1 * q) = q * B 1 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using entry 0 0
  have at01 : B 0 0 * q = q * B 1 1 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using entry 0 1
  have at02 : q = 0 ∨ B 1 2 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using entry 0 2
  have at12 : q = 0 ∨ B 0 2 = 0 := by simpa [Matrix.mul_apply, Fin.sum_univ_three] using entry 1 2
  have cancel (t : ℝ) (eq : q * t = 0) := (mul_eq_zero.mp eq).resolve_left nz
  have off : B 1 0 = -B 0 1 := by
    have := cancel (B 1 0 + B 0 1) (by linear_combination -at00)
    linarith
  have diag : B 1 1 = B 0 0 := by
    have := cancel (B 1 1 - B 0 0) (by linear_combination -at01)
    linarith
  have zero12 : B 1 2 = 0 := at02.resolve_left nz
  have zero02 : B 0 2 = 0 := at12.resolve_left nz
  have f0 := congrFun field 0
  have f1 := congrFun field 1
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three] at f0 f1
  refine ⟨B 0 0, B 0 1, B 2 2, v 2, ?_, ?_, ?_⟩
  · intro h
    exact nz (by simp [q, off, h])
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [chiralAxis, ← axis, zero02, zero12, off, diag]
  · funext i
    fin_cases i <;> simp [chiralAxis, f0.resolve_left nz, f1.resolve_left nz]

/-- Rotate the skew axis to the third coordinate and reduce the exchange and
field simultaneously. The field may vanish. -/
theorem exists_frame (p : Parameters) (hp : chiralFullRankAxial p) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (x d K b : ℝ),
      O.transpose * O = 1 ∧ O.col 1 = crossProduct (O.col 2) (O.col 0) ∧
      d ≠ 0 ∧ coordinates p O = chiralAxis x d K b := by
  let u := ![p.J 2 1 - p.J 1 2, p.J 0 2 - p.J 2 0, p.J 1 0 - p.J 0 1]
  have hn : u ≠ 0 := by
    intro h
    have e0 := congrFun h 0
    have e1 := congrFun h 1
    have e2 := congrFun h 2
    simp [u] at e0 e1 e2
    apply hp.1
    ext i j
    fin_cases i <;> fin_cases j <;> simp <;> linarith
  have kernel : (p.J - p.J.transpose).mulVec u = 0 := by
    funext i
    fin_cases i <;> simp [u, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
  obtain ⟨v,hv⟩ := transverse_vector u hn
  obtain ⟨O,r,hr,dir,orth,orient,_⟩ := field_frame_of_line u v hn hv
  let B := O.transpose * p.J * O
  let rot := fun M : Matrix (Fin 3) (Fin 3) ℝ => O.transpose * M * O
  have inv := mul_eq_one_comm.mp orth
  have trans : B.transpose = rot p.J.transpose := by simp [B, rot, Matrix.transpose_mul, Matrix.mul_assoc]
  have prod (M L : Matrix (Fin 3) (Fin 3) ℝ) : rot M * rot L = rot (M * L) := by
    simp only [rot, Matrix.mul_assoc, ← Matrix.mul_assoc O O.transpose, inv, one_mul]
  have normal : B * B.transpose = B.transpose * B := by
    change rot p.J * B.transpose = B.transpose * rot p.J
    rw [trans, prod, prod, hp.2.2.1]
  have undo (M : Matrix (Fin 3) (Fin 3) ℝ) : O * rot M * O.transpose = M := by
    simp only [rot, Matrix.mul_assoc, inv, mul_one, ← Matrix.mul_assoc O O.transpose, one_mul]
  have ns : ¬ B.IsSymm := by
    intro h
    apply hp.1
    change p.J.transpose = p.J
    rw [← undo p.J.transpose, ← trans, h.eq]
    exact undo p.J
  have diff : B - B.transpose = rot (p.J - p.J.transpose) := by rw [trans]; simp [rot, B, mul_sub, sub_mul]
  rw [dir, Matrix.mulVec_smul] at kernel
  have z := (smul_eq_zero.mp kernel).resolve_left hr.ne'
  have col : ∀ i, B i 2 = B 2 i := by
    have eq : (B - B.transpose).col 2 = 0 := by
      rw [diff, show rot (p.J - p.J.transpose) = O.transpose * (p.J - p.J.transpose) * O from rfl]
      change (O.transpose * (p.J - p.J.transpose)).mulVec (O.col 2) = 0
      rw [← Matrix.mulVec_mulVec, z, Matrix.mulVec_zero]
    exact fun i => sub_eq_zero.mp (congrFun eq i)
  have field : (B - B.transpose).mulVec (O.transpose.mulVec p.b) = 0 := by
    rw [diff]
    simp only [rot, Matrix.mulVec_mulVec, Matrix.mul_assoc, inv, mul_one]
    rw [← Matrix.mulVec_mulVec, hp.2.2.2, Matrix.mulVec_zero]
  obtain ⟨x,d,K,b,hd,shape,fieldShape⟩ := rotated_shape B _ ns normal col field
  exact ⟨O,x,d,K,b,orth,orient,hd, congrArg₂ Parameters.mk shape fieldShape⟩

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial
