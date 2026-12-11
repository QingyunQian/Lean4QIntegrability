module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.EightVertex
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The auxiliary trace propagates the polynomial eight-vertex intertwiner around
a finite ring. A nonzero determinant suffices over an integral domain. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open scoped Kronecker
open Matrix
variable {K : Type*} [CommRing K]

def row (g A B : K) : (N : ℕ) → (Fin N → Spin) → (Fin N → Spin) → Matrix Spin Spin K
  | 0, _, _ => 1
  | N + 1, s, t => vertex g A B (s 0) (t 0) * row g A B N (Fin.tail s) (Fin.tail t)

def transfer (g A B : K) (N : ℕ) : Matrix (Fin N → Spin) (Fin N → Spin) K :=
  fun s t => (row g A B N s t).trace

private def doubleRow (g A B a b : K) (N : ℕ) (s t : Fin N → Spin) : Matrix Pair Pair K :=
  ∑ m, (row g A B N s m) ⊗ₖ (row g a b N m t)

private theorem doubleRow_succ (g A B a b : K) (N : ℕ) (s t : Fin (N + 1) → Spin) :
    doubleRow g A B a b (N + 1) s t =
      doubleVertex g A B a b (s 0) (t 0) * doubleRow g A B a b N (Fin.tail s) (Fin.tail t) := by
  classical
  unfold doubleRow doubleVertex
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Spin)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, row, Fin.cons_zero, Fin.tail_cons,
    Matrix.mul_kronecker_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private theorem trace_doubleRow (g A B a b : K) (N : ℕ) (s t : Fin N → Spin) :
    (doubleRow g A B a b N s t).trace = (transfer g A B N * transfer g a b N) s t := by
  simp only [doubleRow, Matrix.trace_sum, Matrix.trace_kronecker, Matrix.mul_apply, transfer]

private theorem row_exchange {g z A B a b : K} (left : OnCurve g z A B) (right : OnCurve g z a b)
    (N : ℕ) (s t : Fin N → Spin) :
    (intertwiner g A B a b).matrix * doubleRow g A B a b N s t =
      doubleRow g a b A B N s t * (intertwiner g A B a b).matrix := by
  induction N with
  | zero => simp [doubleRow, row]
  | succ N ih =>
    rw [doubleRow_succ, doubleRow_succ, ← Matrix.mul_assoc, local_exchange left right,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

/-- Every pair of regular spectral points gives commuting physical transfers
on every ring, without restrictions on its length or parity. -/
theorem transfer_commute [IsDomain K] {g z A B a b : K} (left : OnCurve g z A B)
    (right : OnCurve g z a b) (regular : (intertwiner g A B a b).matrix.det ≠ 0) (N : ℕ) :
    Commute (transfer g A B N) (transfer g a b N) := by
  ext s t
  let R := (intertwiner g A B a b).matrix
  have equation := congrArg (fun M => (R.adjugate * M).trace) (row_exchange left right N s t)
  change (R.adjugate * (R * _)).trace = (R.adjugate * (_ * R)).trace at equation
  rw [← Matrix.mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.trace_mul_cycle', ← Matrix.mul_assoc, Matrix.mul_adjugate, Matrix.smul_mul, Matrix.one_mul] at equation
  simp only [Matrix.trace_smul, smul_eq_mul, trace_doubleRow] at equation
  exact mul_left_cancel₀ regular equation

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
