module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin.OpenTransfer
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.Crossing
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.RowDerivative
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Algebraic Sklyanin reflection equation and commutativity of the open double-row
eight-vertex transfer matrix for all `z ∈ ℂ` and `g² ≠ 1`, together with its mutually
commuting Hermitian logarithmic-derivative charges. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin

open scoped Kronecker
open Matrix PowerSeries
open XYZZeroField (Spin Pair Weights weights vertex doubleVertex OnCurve intertwiner
  local_exchange Series TwoSeries parallelSeries parallelSeries_zero spectral_onCurve
  extractCommute mapIntertwiner OpSeries physicalDerivative coeff_physicalDerivative)

noncomputable section

section Reflection

variable {K : Type*} [CommRing K]

private def swapPair : Matrix Pair Pair K := fun p q =>
  if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

private def pt1 (M : Matrix Pair Pair K) : Matrix Pair Pair K := fun p q =>
  M (q.1, p.2) (p.1, q.2)

private def flipMat : Matrix Spin Spin K := !![0, 1; -1, 0]

def wSwap (w : Weights K) : Weights K :=
  ⟨w.parallel, w.exchange, w.straight, w.pairFlip⟩

def wCross (w : Weights K) : Weights K :=
  ⟨w.exchange, w.parallel, -w.pairFlip, -w.straight⟩

private def wPT1 (w : Weights K) : Weights K :=
  ⟨w.parallel, w.straight, w.pairFlip, w.exchange⟩

private def wAdj (w : Weights K) : Weights K :=
  let P := w.parallel ^ 2 - w.pairFlip ^ 2
  let H := w.straight ^ 2 - w.exchange ^ 2
  ⟨H * w.parallel, P * w.straight, -(P * w.exchange), -(H * w.pairFlip)⟩

def wDet (w : Weights K) : K :=
  (w.parallel ^ 2 - w.pairFlip ^ 2) * (w.straight ^ 2 - w.exchange ^ 2)

private theorem wMatrix_commute (u v : Weights K) :
    u.matrix * v.matrix = v.matrix * u.matrix := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Weights.matrix, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

private theorem wMatrix_transpose (w : Weights K) :
    w.matrix.transpose = w.matrix := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Weights.matrix]

private theorem wMatrix_mul_adj (w : Weights K) :
    w.matrix * (wAdj w).matrix = wDet w • (1 : Matrix Pair Pair K) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [Weights.matrix, wAdj, wDet, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring

private theorem wAdj_mul_wMatrix (w : Weights K) :
    (wAdj w).matrix * w.matrix = wDet w • (1 : Matrix Pair Pair K) := by
  rw [wMatrix_commute, wMatrix_mul_adj]

private theorem swapPair_mul_wMatrix (w : Weights K) :
    swapPair * w.matrix = (wSwap w).matrix := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapPair, Weights.matrix, wSwap, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem wMatrix_mul_swapPair (w : Weights K) :
    w.matrix * swapPair = (wSwap w).matrix := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapPair, Weights.matrix, wSwap, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

private theorem swapPair_mul_kron (A B : Matrix Spin Spin K) :
    swapPair * (A ⊗ₖ B) = (B ⊗ₖ A) * swapPair := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapPair, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply] <;> ring

private theorem kron_mul_swapPair (A B : Matrix Spin Spin K) :
    (A ⊗ₖ B) * swapPair = swapPair * (B ⊗ₖ A) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapPair, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      Matrix.kroneckerMap_apply] <;> ring

private theorem kron_comm (A B : Matrix Spin Spin K) :
    (A ⊗ₖ (1 : Matrix Spin Spin K)) * ((1 : Matrix Spin Spin K) ⊗ₖ B) =
      ((1 : Matrix Spin Spin K) ⊗ₖ B) * (A ⊗ₖ (1 : Matrix Spin Spin K)) := by
  rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, one_mul, mul_one, one_mul]

private theorem neg_kron_left (A B : Matrix Spin Spin K) :
    (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply]

private theorem sum_kron_left {ι : Type*} (s : Finset ι) (f : ι → Matrix Spin Spin K)
    (B : Matrix Spin Spin K) :
    (∑ x ∈ s, f x) ⊗ₖ B = ∑ x ∈ s, f x ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply, Finset.sum_mul]

private theorem kron_sum_right {ι : Type*} (s : Finset ι) (A : Matrix Spin Spin K)
    (f : ι → Matrix Spin Spin K) :
    A ⊗ₖ (∑ x ∈ s, f x) = ∑ x ∈ s, A ⊗ₖ f x := by
  ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply, Finset.mul_sum]

private theorem kron_mul_left (A B : Matrix Spin Spin K) :
    (A * B) ⊗ₖ (1 : Matrix Spin Spin K) = (A ⊗ₖ 1) * (B ⊗ₖ 1) := by
  rw [← Matrix.mul_kronecker_mul, mul_one]

private theorem kron_mul_right (A B : Matrix Spin Spin K) :
    (1 : Matrix Spin Spin K) ⊗ₖ (A * B) = (1 ⊗ₖ A) * (1 ⊗ₖ B) := by
  rw [← Matrix.mul_kronecker_mul, mul_one]

private theorem kron_join (A B : Matrix Spin Spin K) :
    (A ⊗ₖ (1 : Matrix Spin Spin K)) * ((1 : Matrix Spin Spin K) ⊗ₖ B) = A ⊗ₖ B := by
  rw [← Matrix.mul_kronecker_mul, mul_one, one_mul]

private theorem pt1_wMatrix (w : Weights K) :
    pt1 w.matrix = (wPT1 w).matrix := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [pt1, Weights.matrix, wPT1]

private theorem pt1_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix Pair Pair K) :
    pt1 (∑ x ∈ s, f x) = ∑ x ∈ s, pt1 (f x) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [pt1, Matrix.sum_apply]

private theorem pt1_mul_left_one (X : Matrix Spin Spin K) (Q : Matrix Pair Pair K) :
    pt1 ((X ⊗ₖ (1 : Matrix Spin Spin K)) * Q) =
      pt1 Q * (X.transpose ⊗ₖ (1 : Matrix Spin Spin K)) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [pt1, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

private theorem pt1_mul_right_one (Q : Matrix Pair Pair K) (Y : Matrix Spin Spin K) :
    pt1 (Q * (Y ⊗ₖ (1 : Matrix Spin Spin K))) =
      (Y.transpose ⊗ₖ (1 : Matrix Spin Spin K)) * pt1 Q := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [pt1, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.one_apply, mul_comm]

private theorem pt1_mul_left_two (X : Matrix Spin Spin K) (Q : Matrix Pair Pair K) :
    pt1 (((1 : Matrix Spin Spin K) ⊗ₖ X) * Q) =
      ((1 : Matrix Spin Spin K) ⊗ₖ X) * pt1 Q := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [pt1, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem pt1_mul_right_two (Q : Matrix Pair Pair K) (Y : Matrix Spin Spin K) :
    pt1 (Q * ((1 : Matrix Spin Spin K) ⊗ₖ Y)) =
      pt1 Q * ((1 : Matrix Spin Spin K) ⊗ₖ Y) := by
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [pt1, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.kroneckerMap_apply, Matrix.one_apply]

private theorem flip_mul_neg_flip :
    (flipMat : Matrix Spin Spin K) * (-flipMat) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem neg_flip_mul_flip :
    -(flipMat : Matrix Spin Spin K) * flipMat = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [flipMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem flip_vertex_cross (g A B : K) (s t : Spin) :
    flipMat * vertex g (-B) (-A) s t * (-flipMat) = -(vertex g A B s t).transpose := by
  ext i j
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [flipMat, vertex, weights, Weights.matrix, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.vecMul, dotProduct] <;> ring

private theorem qc_eq_wCross (w : Weights K) :
    swapPair * ((1 : Matrix Spin Spin K) ⊗ₖ flipMat) * w.matrix *
      (-(flipMat ⊗ₖ (1 : Matrix Spin Spin K))) = (wCross w).matrix := by
  ext ⟨i, j⟩ ⟨k, l⟩
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp [swapPair, flipMat, Weights.matrix, wCross, Matrix.mul_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.kroneckerMap_apply]

private theorem trace_closure_left (w : Weights K) (A B : Matrix Spin Spin K) :
    ((wPT1 (wAdj w)).matrix * (A ⊗ₖ (1 : Matrix Spin Spin K)) * (wPT1 w).matrix *
      ((1 : Matrix Spin Spin K) ⊗ₖ B)).trace = wDet w * (A.trace * B.trace) := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.mul_apply, Weights.matrix, wPT1, wAdj, wDet, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_mul,
    mul_one, one_mul, add_zero, zero_add]
  ring

private theorem trace_closure_right (w : Weights K) (A B : Matrix Spin Spin K) :
    ((wPT1 (wAdj w)).matrix * ((1 : Matrix Spin Spin K) ⊗ₖ B) * (wPT1 w).matrix *
      (A ⊗ₖ (1 : Matrix Spin Spin K))).trace = wDet w * (B.trace * A.trace) := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two,
    Matrix.mul_apply, Weights.matrix, wPT1, wAdj, wDet, Matrix.kroneckerMap_apply,
    Matrix.one_apply, ↓reduceIte, Fin.isValue, Fin.reduceEq, mul_zero, zero_mul,
    mul_one, one_mul, add_zero, zero_add]
  ring

private def doubleRow (g A B a b : K) (N : ℕ) (s t : Fin N → Spin) : Matrix Pair Pair K :=
  ∑ m : Fin N → Spin, zrow g A B N s m ⊗ₖ zrow g a b N m t

private def doubleRowRev (g A B a b : K) (N : ℕ) (s t : Fin N → Spin) : Matrix Pair Pair K :=
  ∑ m : Fin N → Spin, rowRev g A B N s m ⊗ₖ rowRev g a b N m t

private theorem doubleRow_succ (g A B a b : K) (N : ℕ) (s t : Fin (N + 1) → Spin) :
    doubleRow g A B a b (N + 1) s t =
      doubleVertex g A B a b (s 0) (t 0) * doubleRow g A B a b N (Fin.tail s) (Fin.tail t) := by
  classical
  unfold doubleRow doubleVertex
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Spin)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, zrow, XYZZeroField.row, Fin.cons_zero, Fin.tail_cons,
    Matrix.mul_kronecker_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private theorem row_exchange {g z A B a b : K} (left : OnCurve g z A B) (right : OnCurve g z a b)
    (N : ℕ) (s t : Fin N → Spin) :
    (intertwiner g A B a b).matrix * doubleRow g A B a b N s t =
      doubleRow g a b A B N s t * (intertwiner g A B a b).matrix := by
  induction N with
  | zero => simp [doubleRow, zrow, XYZZeroField.row]
  | succ N ih =>
    rw [doubleRow_succ, doubleRow_succ, ← Matrix.mul_assoc, local_exchange left right,
      Matrix.mul_assoc, ih, ← Matrix.mul_assoc]

private theorem qm_row_exchange {g z A B a b : K} (left : OnCurve g z A B) (right : OnCurve g z a b)
    (N : ℕ) (s t : Fin N → Spin) :
    (wSwap (intertwiner g A B a b)).matrix * doubleRow g A B a b N s t =
      (∑ m : Fin N → Spin,
        ((1 : Matrix Spin Spin K) ⊗ₖ zrow g a b N s m) *
          (zrow g A B N m t ⊗ₖ (1 : Matrix Spin Spin K))) *
        (wSwap (intertwiner g A B a b)).matrix := by
  have h1 : (wSwap (intertwiner g A B a b)).matrix * doubleRow g A B a b N s t =
      swapPair * doubleRow g a b A B N s t * (intertwiner g A B a b).matrix := by
    rw [← swapPair_mul_wMatrix, Matrix.mul_assoc, row_exchange left right, ← Matrix.mul_assoc]
  rw [h1, ← swapPair_mul_wMatrix, ← Matrix.mul_assoc]
  refine congrArg (· * (intertwiner g A B a b).matrix) ?_
  rw [doubleRow, Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [swapPair_mul_kron,
    show (zrow g A B N m t) ⊗ₖ (zrow g a b N s m) =
      ((1 : Matrix Spin Spin K) ⊗ₖ zrow g a b N s m) *
        (zrow g A B N m t ⊗ₖ (1 : Matrix Spin Spin K)) by rw [← kron_comm, kron_join]]

private theorem qm_rowRev_exchange {g z A B a b : K}
    (left : OnCurve g z A B) (right : OnCurve g z a b)
    (N : ℕ) (s t : Fin N → Spin) :
    (wSwap (intertwiner g A B a b)).matrix * doubleRowRev g A B a b N s t =
      (∑ m : Fin N → Spin,
        ((1 : Matrix Spin Spin K) ⊗ₖ rowRev g a b N s m) *
          (rowRev g A B N m t ⊗ₖ (1 : Matrix Spin Spin K))) *
        (wSwap (intertwiner g A B a b)).matrix := by
  have htr := congrArg Matrix.transpose (row_exchange left right N t s)
  simp only [Matrix.transpose_mul, wMatrix_transpose] at htr
  have hl : (doubleRow g A B a b N t s).transpose =
      ∑ m : Fin N → Spin, rowRev g A B N m t ⊗ₖ rowRev g a b N s m := by
    simp only [doubleRow, Matrix.transpose_sum, Matrix.kroneckerMap_transpose, rowRev]
  have hr : (doubleRow g a b A B N t s).transpose =
      ∑ m : Fin N → Spin, rowRev g a b N m t ⊗ₖ rowRev g A B N s m := by
    simp only [doubleRow, Matrix.transpose_sum, Matrix.kroneckerMap_transpose, rowRev]
  rw [hl, hr] at htr
  have hmul := congrArg (· * swapPair) htr.symm
  simp only [Matrix.mul_assoc] at hmul
  have hlhs : (∑ m, rowRev g a b N m t ⊗ₖ rowRev g A B N s m) * swapPair =
      swapPair * doubleRowRev g A B a b N s t := by
    simp only [doubleRowRev, Finset.sum_mul, Finset.mul_sum, kron_mul_swapPair]
  have hrhs : (∑ m, rowRev g A B N m t ⊗ₖ rowRev g a b N s m) =
      ∑ m, ((1 : Matrix Spin Spin K) ⊗ₖ rowRev g a b N s m) *
        (rowRev g A B N m t ⊗ₖ (1 : Matrix Spin Spin K)) := by
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [← kron_comm, kron_join]
  rw [hlhs, ← Matrix.mul_assoc, wMatrix_mul_swapPair, ← swapPair_mul_wMatrix, hrhs] at hmul
  simpa only [wMatrix_mul_swapPair, swapPair_mul_wMatrix] using hmul

private theorem local_step1 {g z A B a b : K}
    (left : OnCurve g z A B) (right : OnCurve g z a b) (s t : Spin) :
    let M := (wPT1 (wCross (intertwiner g (-B) (-A) a b))).matrix
    ∑ m : Spin, (vertex g A B s m ⊗ₖ (1 : Matrix Spin Spin K)) * M *
        ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b m t) =
      ∑ m : Spin, ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b s m) * M *
        (vertex g A B m t ⊗ₖ (1 : Matrix Spin Spin K)) := by
  intro M
  let F1 : Matrix Pair Pair K := flipMat ⊗ₖ (1 : Matrix Spin Spin K)
  let F2 : Matrix Pair Pair K := (1 : Matrix Spin Spin K) ⊗ₖ flipMat
  let W := (intertwiner g (-B) (-A) a b).matrix
  let Qc := swapPair * F2 * W * (-F1)
  have hF1_inv : (-F1) * F1 = 1 := by
    rw [Matrix.neg_mul, show F1 * F1 = (flipMat * flipMat) ⊗ₖ (1 : Matrix Spin Spin K) by
        dsimp [F1]; rw [← Matrix.mul_kronecker_mul, mul_one],
      ← neg_kron_left, ← Matrix.neg_mul, neg_flip_mul_flip, Matrix.one_kronecker_one]
  have hF1_conj (X : Matrix Spin Spin K) :
      F1 * (X ⊗ₖ (1 : Matrix Spin Spin K)) * (-F1) =
        (flipMat * X * (-flipMat)) ⊗ₖ (1 : Matrix Spin Spin K) := by
    rw [Matrix.mul_neg, show F1 * (X ⊗ₖ (1 : Matrix Spin Spin K)) * F1 =
        (flipMat * X * flipMat) ⊗ₖ (1 : Matrix Spin Spin K) by
          dsimp [F1]; rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, mul_one, mul_one],
      ← neg_kron_left, Matrix.mul_neg]
  have hF1_comm2 (Y : Matrix Spin Spin K) :
      ((1 : Matrix Spin Spin K) ⊗ₖ Y) * (-F1) = (-F1) * ((1 : Matrix Spin Spin K) ⊗ₖ Y) := by
    simp only [F1, Matrix.mul_neg, Matrix.neg_mul, kron_comm]
  have hPF2_swap (Y X : Matrix Spin Spin K) :
      swapPair * F2 * (Y ⊗ₖ X) = ((flipMat * X) ⊗ₖ (1 : Matrix Spin Spin K)) *
        ((1 : Matrix Spin Spin K) ⊗ₖ Y) * swapPair := by
    calc swapPair * F2 * (Y ⊗ₖ X)
        = swapPair * (Y ⊗ₖ (flipMat * X)) := by
          dsimp [F2]; rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, one_mul]
      _ = ((flipMat * X) ⊗ₖ Y) * swapPair := swapPair_mul_kron _ _
      _ = ((flipMat * X) ⊗ₖ (1 : Matrix Spin Spin K)) *
            ((1 : Matrix Spin Spin K) ⊗ₖ Y) * swapPair := by
          rw [kron_join]
  have hPF2_F1 (X : Matrix Spin Spin K) :
      ((flipMat * X) ⊗ₖ (1 : Matrix Spin Spin K)) =
        ((flipMat * X * (-flipMat)) ⊗ₖ (1 : Matrix Spin Spin K)) * F1 := by
    dsimp [F1]
    rw [← Matrix.mul_kronecker_mul, mul_one, Matrix.mul_assoc, neg_flip_mul_flip, mul_one]
  have hQc_eq : Qc = (wCross (intertwiner g (-B) (-A) a b)).matrix := qc_eq_wCross _
  have hM_eq : pt1 Qc = M := by rw [hQc_eq, pt1_wMatrix]
  have hex := local_exchange left.cross right s t
  have hmul := congrArg (fun X => swapPair * F2 * X * (-F1)) hex
  have hlhs : swapPair * F2 * (W * doubleVertex g (-B) (-A) a b s t) * (-F1) =
      -∑ m : Spin, Qc * ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b m t) *
        ((vertex g A B s m).transpose ⊗ₖ (1 : Matrix Spin Spin K)) := by
    simp only [doubleVertex, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hsplit : vertex g (-B) (-A) s m ⊗ₖ vertex g a b m t =
        ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b m t) *
          (vertex g (-B) (-A) s m ⊗ₖ (1 : Matrix Spin Spin K)) := by
      rw [← kron_comm, kron_join]
    calc swapPair * F2 * (W * (vertex g (-B) (-A) s m ⊗ₖ vertex g a b m t)) * (-F1)
        = swapPair * F2 * W * ((-F1) * F1) *
            (((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b m t) *
              (vertex g (-B) (-A) s m ⊗ₖ (1 : Matrix Spin Spin K))) * (-F1) := by
            rw [hF1_inv, mul_one, hsplit]; simp only [Matrix.mul_assoc]
      _ = Qc * ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b m t) *
            (F1 * (vertex g (-B) (-A) s m ⊗ₖ (1 : Matrix Spin Spin K)) * (-F1)) := by
            have hcomm : F1 * ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b m t) =
                ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b m t) * F1 := by
              simp only [F1, kron_comm]
            simp only [Qc, Matrix.mul_assoc]
            rw [← Matrix.mul_assoc F1 ((1 : Matrix Spin Spin K) ⊗ₖ _), hcomm]
            simp only [Matrix.mul_assoc]
      _ = -(Qc * ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b m t) *
            ((vertex g A B s m).transpose ⊗ₖ (1 : Matrix Spin Spin K))) := by
            rw [hF1_conj, flip_vertex_cross, neg_kron_left, Matrix.mul_neg]
  have hrhs : swapPair * F2 * (doubleVertex g a b (-B) (-A) s t * W) * (-F1) =
      -∑ m : Spin, ((vertex g A B m t).transpose ⊗ₖ (1 : Matrix Spin Spin K)) *
        ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b s m) * Qc := by
    simp only [doubleVertex, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hF2_comm : swapPair * F2 = (flipMat ⊗ₖ (1 : Matrix Spin Spin K)) * swapPair :=
      swapPair_mul_kron _ _
    have hP : swapPair * F2 * ((vertex g a b s m ⊗ₖ vertex g (-B) (-A) m t) * W) * (-F1) =
        ((flipMat * vertex g (-B) (-A) m t * (-flipMat)) ⊗ₖ (1 : Matrix Spin Spin K)) *
          ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b s m) * Qc := by
      have hmid : swapPair * F2 * (vertex g a b s m ⊗ₖ vertex g (-B) (-A) m t) =
          ((flipMat * vertex g (-B) (-A) m t * (-flipMat)) ⊗ₖ (1 : Matrix Spin Spin K)) *
            ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b s m) * (swapPair * F2) := by
        rw [hPF2_swap, hPF2_F1, hF2_comm,
          show ((flipMat * vertex g (-B) (-A) m t * (-flipMat)) ⊗ₖ (1 : Matrix Spin Spin K)) * F1 *
              ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b s m) * swapPair =
            ((flipMat * vertex g (-B) (-A) m t * (-flipMat)) ⊗ₖ (1 : Matrix Spin Spin K)) *
              (F1 * ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b s m)) * swapPair by
              simp only [Matrix.mul_assoc],
          show F1 * ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b s m) =
            ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b s m) * F1 by simp only [F1, kron_comm]]
        simp only [F1, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (swapPair * F2), hmid]
      simp only [Qc, Matrix.mul_assoc]
    rw [hP, flip_vertex_cross, neg_kron_left, Matrix.neg_mul, Matrix.neg_mul]
  rw [hlhs, hrhs] at hmul
  have hpt := congrArg pt1 (neg_injective hmul)
  simp only [pt1_sum] at hpt
  calc ∑ m : Spin, (vertex g A B s m ⊗ₖ (1 : Matrix Spin Spin K)) * M *
          ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b m t)
      = ∑ m : Spin, pt1 (Qc * ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b m t) *
          ((vertex g A B s m).transpose ⊗ₖ (1 : Matrix Spin Spin K))) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [pt1_mul_right_one, pt1_mul_right_two, Matrix.transpose_transpose, hM_eq,
            Matrix.mul_assoc]
    _ = ∑ m : Spin, pt1 (((vertex g A B m t).transpose ⊗ₖ (1 : Matrix Spin Spin K)) *
          ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b s m) * Qc) := hpt
    _ = ∑ m : Spin, ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b s m) * M *
          (vertex g A B m t ⊗ₖ (1 : Matrix Spin Spin K)) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Matrix.mul_assoc ((vertex g A B m t).transpose ⊗ₖ 1), pt1_mul_left_one,
            pt1_mul_left_two, Matrix.transpose_transpose, hM_eq]

private theorem step1_row {g z A B a b : K}
    (left : OnCurve g z A B) (right : OnCurve g z a b) (N : ℕ) (s t : Fin N → Spin) :
    let M := (wPT1 (wCross (intertwiner g (-B) (-A) a b))).matrix
    ∑ m : Fin N → Spin, (rowRev g A B N s m ⊗ₖ (1 : Matrix Spin Spin K)) * M *
        ((1 : Matrix Spin Spin K) ⊗ₖ zrow g a b N m t) =
      ∑ m : Fin N → Spin, ((1 : Matrix Spin Spin K) ⊗ₖ zrow g a b N s m) * M *
        (rowRev g A B N m t ⊗ₖ (1 : Matrix Spin Spin K)) := by
  intro M
  induction N with
  | zero =>
    simp [rowRev, zrow, XYZZeroField.row]
  | succ N ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Spin)).sum_comp,
      ← (Fin.consEquiv (fun _ : Fin (N + 1) => Spin)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, rowRev_succ, zrow, XYZZeroField.row,
      Fin.cons_zero, Fin.tail_cons]
    calc ∑ m0 : Spin, ∑ m' : Fin N → Spin,
            ((rowRev g A B N (Fin.tail s) m' * vertex g A B (s 0) m0) ⊗ₖ 1) * M *
              (1 ⊗ₖ (vertex g a b m0 (t 0) * XYZZeroField.row g a b N m' (Fin.tail t)))
        = ∑ m' : Fin N → Spin,
            (rowRev g A B N (Fin.tail s) m' ⊗ₖ (1 : Matrix Spin Spin K)) *
              (∑ m0 : Spin, (vertex g A B (s 0) m0 ⊗ₖ 1) * M * (1 ⊗ₖ vertex g a b m0 (t 0))) *
              ((1 : Matrix Spin Spin K) ⊗ₖ XYZZeroField.row g a b N m' (Fin.tail t)) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m' _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
            refine Finset.sum_congr rfl fun m0 _ => ?_
            rw [kron_mul_left, kron_mul_right]
            simp only [Matrix.mul_assoc]
      _ = ∑ m' : Fin N → Spin,
            (rowRev g A B N (Fin.tail s) m' ⊗ₖ (1 : Matrix Spin Spin K)) *
              (∑ m0 : Spin, (1 ⊗ₖ vertex g a b (s 0) m0) * M * (vertex g A B m0 (t 0) ⊗ₖ 1)) *
              ((1 : Matrix Spin Spin K) ⊗ₖ XYZZeroField.row g a b N m' (Fin.tail t)) := by
            dsimp only [M]
            simp_rw [local_step1 left right (s 0) (t 0)]
      _ = ∑ m0 : Spin,
            ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b (s 0) m0) *
              (∑ m' : Fin N → Spin,
                (rowRev g A B N (Fin.tail s) m' ⊗ₖ 1) * M * (1 ⊗ₖ XYZZeroField.row g a b N m' (Fin.tail t))) *
              (vertex g A B m0 (t 0) ⊗ₖ (1 : Matrix Spin Spin K)) := by
            simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m0 _ => ?_
            refine Finset.sum_congr rfl fun m' _ => ?_
            rw [← Matrix.mul_assoc (rowRev g A B N (Fin.tail s) m' ⊗ₖ 1) (1 ⊗ₖ vertex g a b (s 0) m0),
              kron_comm, Matrix.mul_assoc (1 ⊗ₖ vertex g a b (s 0) m0),
              kron_comm (vertex g A B m0 (t 0)) (XYZZeroField.row g a b N m' (Fin.tail t))]
      _ = ∑ m0 : Spin,
            ((1 : Matrix Spin Spin K) ⊗ₖ vertex g a b (s 0) m0) *
              (∑ m' : Fin N → Spin,
                (1 ⊗ₖ XYZZeroField.row g a b N (Fin.tail s) m') * M * (rowRev g A B N m' (Fin.tail t) ⊗ₖ 1)) *
              (vertex g A B m0 (t 0) ⊗ₖ (1 : Matrix Spin Spin K)) := by
            simp_rw [ih (Fin.tail s) (Fin.tail t)]
      _ = ∑ m0 : Spin, ∑ m' : Fin N → Spin,
            ((1 : Matrix Spin Spin K) ⊗ₖ (vertex g a b (s 0) m0 * XYZZeroField.row g a b N (Fin.tail s) m')) * M *
              ((rowRev g A B N m' (Fin.tail t) * vertex g A B m0 (t 0)) ⊗ₖ 1) := by
            refine Finset.sum_congr rfl fun m0 _ => ?_
            simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
            refine Finset.sum_congr rfl fun m' _ => ?_
            rw [kron_mul_right, kron_mul_left]
            simp only [Matrix.mul_assoc]

private theorem step1_row_rev {g z A B a b : K}
    (left : OnCurve g z A B) (right : OnCurve g z a b) (N : ℕ) (s t : Fin N → Spin) :
    let M := (wPT1 (wCross (intertwiner g (-B) (-A) a b))).matrix
    ∑ m : Fin N → Spin, (zrow g A B N s m ⊗ₖ (1 : Matrix Spin Spin K)) * M *
        ((1 : Matrix Spin Spin K) ⊗ₖ rowRev g a b N m t) =
      ∑ m : Fin N → Spin, ((1 : Matrix Spin Spin K) ⊗ₖ rowRev g a b N s m) * M *
        (zrow g A B N m t ⊗ₖ (1 : Matrix Spin Spin K)) := by
  intro M
  have htr := congrArg Matrix.transpose (step1_row left right N t s)
  have hk1 (X : Matrix Spin Spin K) : (X ⊗ₖ (1 : Matrix Spin Spin K)).transpose = X.transpose ⊗ₖ 1 := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
  have hk2 (X : Matrix Spin Spin K) : ((1 : Matrix Spin Spin K) ⊗ₖ X).transpose = 1 ⊗ₖ X.transpose := by
    ext ⟨i, j⟩ ⟨k, l⟩; simp [Matrix.kroneckerMap_apply, Matrix.one_apply, eq_comm]
  simp only [Matrix.transpose_sum, Matrix.transpose_mul, wMatrix_transpose,
    hk1, hk2] at htr
  simpa only [rowRev, Matrix.transpose_transpose, M, Matrix.mul_assoc] using htr.symm

/-- Exact Sklyanin reflection equation for the eight-vertex double-row monodromy matrices. -/
private theorem reflection_equation {g z A B a b : K}
    (left : OnCurve g z A B) (right : OnCurve g z a b) (N : ℕ) (s t : Fin N → Spin) :
    let Qm := (wSwap (intertwiner g A B a b)).matrix
    let M := (wPT1 (wCross (intertwiner g (-B) (-A) a b))).matrix
    Qm * (∑ m : Fin N → Spin,
        (doubleAux g A B N s m ⊗ₖ (1 : Matrix Spin Spin K)) * M *
          ((1 : Matrix Spin Spin K) ⊗ₖ doubleAux g a b N m t)) =
      (∑ m : Fin N → Spin,
        ((1 : Matrix Spin Spin K) ⊗ₖ doubleAux g a b N s m) * M *
          (doubleAux g A B N m t ⊗ₖ (1 : Matrix Spin Spin K))) * Qm := by
  intro Qm M
  have hS1 := fun (p q : Fin N → Spin) => step1_row left right N p q
  have hS1r := fun (p q : Fin N → Spin) => step1_row_rev left right N p q
  have hQ2 := fun (p q : Fin N → Spin) => qm_row_exchange left right N p q
  have hQ3 := fun (p q : Fin N → Spin) => qm_rowRev_exchange left right N p q
  dsimp only [Qm, M]
  calc (wSwap (intertwiner g A B a b)).matrix *
        (∑ m, (doubleAux g A B N s m ⊗ₖ 1) * M * (1 ⊗ₖ doubleAux g a b N m t))
      = ∑ p, ∑ q, ∑ m, Qm * (zrow g A B N s p ⊗ₖ 1) *
          ((rowRev g A B N p m ⊗ₖ 1) * M * (1 ⊗ₖ zrow g a b N m q)) *
          (1 ⊗ₖ rowRev g a b N q t) := by
          simp only [doubleAux, sum_kron_left, kron_sum_right, kron_mul_left, kron_mul_right,
            Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
          conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
    _ = ∑ p, ∑ q, ∑ m, Qm * (zrow g A B N s p ⊗ₖ 1) *
          ((1 ⊗ₖ zrow g a b N p m) * M * (rowRev g A B N m q ⊗ₖ 1)) *
          (1 ⊗ₖ rowRev g a b N q t) := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_mul, ← Finset.mul_sum]
          conv_rhs => rw [← Finset.sum_mul, ← Finset.mul_sum]
          exact congrArg (fun X => Qm * (zrow g A B N s p ⊗ₖ 1) * X * (1 ⊗ₖ rowRev g a b N q t)) (hS1 p q)
    _ = ∑ m, ∑ q, (Qm * doubleRow g A B a b N s m) * M *
          (rowRev g A B N m q ⊗ₖ 1) * (1 ⊗ₖ rowRev g a b N q t) := by
          conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [Finset.sum_comm]
          simp only [doubleRow, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun p _ => ?_
          rw [show Qm * (zrow g A B N s p ⊗ₖ 1) *
                ((1 ⊗ₖ zrow g a b N p m) * M * (rowRev g A B N m q ⊗ₖ 1)) *
                (1 ⊗ₖ rowRev g a b N q t) =
              Qm * ((zrow g A B N s p ⊗ₖ 1) * (1 ⊗ₖ zrow g a b N p m)) * M *
                (rowRev g A B N m q ⊗ₖ 1) * (1 ⊗ₖ rowRev g a b N q t) by
                simp only [Matrix.mul_assoc], kron_join]
    _ = ∑ m, (∑ p, (1 ⊗ₖ zrow g a b N s p) * (zrow g A B N p m ⊗ₖ 1)) * M *
          (Qm * doubleRowRev g A B a b N m t) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          rw [show Qm * doubleRow g A B a b N s m =
              (∑ p, (1 ⊗ₖ zrow g a b N s p) * (zrow g A B N p m ⊗ₖ 1)) * Qm from hQ2 s m]
          simp only [doubleRowRev, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [show (rowRev g A B N m q ⊗ₖ (1 : Matrix Spin Spin K)) *
                ((1 : Matrix Spin Spin K) ⊗ₖ rowRev g a b N q t) =
              rowRev g A B N m q ⊗ₖ rowRev g a b N q t from kron_join _ _]
          rw [← Matrix.mul_assoc Qm M, show Qm * M = M * Qm from
            wMatrix_commute (wSwap (intertwiner g A B a b))
              (wPT1 (wCross (intertwiner g (-B) (-A) a b))), Matrix.mul_assoc M Qm]
    _ = ∑ p, ∑ q, ∑ m, (1 ⊗ₖ zrow g a b N s p) *
          ((zrow g A B N p m ⊗ₖ 1) * M * (1 ⊗ₖ rowRev g a b N m q)) *
          (rowRev g A B N q t ⊗ₖ 1) * Qm := by
          have : ∀ m, Qm * doubleRowRev g A B a b N m t =
              (∑ q, (1 ⊗ₖ rowRev g a b N m q) * (rowRev g A B N q t ⊗ₖ 1)) * Qm :=
            fun m => hQ3 m t
          simp_rw [this]
          simp only [Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
          conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => Finset.sum_comm
    _ = ∑ p, ∑ q, ∑ m, (1 ⊗ₖ zrow g a b N s p) *
          ((1 ⊗ₖ rowRev g a b N p m) * M * (zrow g A B N m q ⊗ₖ 1)) *
          (rowRev g A B N q t ⊗ₖ 1) * Qm := by
          refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          conv_rhs => rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
          exact congrArg (fun X => (1 ⊗ₖ zrow g a b N s p) * X * (rowRev g A B N q t ⊗ₖ 1) * Qm) (hS1r p q)
    _ = (∑ m, (1 ⊗ₖ doubleAux g a b N s m) * M * (doubleAux g A B N m t ⊗ₖ 1)) * Qm := by
          simp only [doubleAux, sum_kron_left, kron_sum_right, kron_mul_left, kron_mul_right,
            Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
          conv_lhs => arg 2; ext p; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          conv_lhs => arg 2; ext m; rw [Finset.sum_comm]

/-- Over an integral domain, two regular spectral points yield commuting open double-row
transfer matrices at every chain length. -/
theorem openTransfer_commute [IsDomain K] {g z A B a b : K}
    (left : OnCurve g z A B) (right : OnCurve g z a b)
    (regM : wDet (wSwap (intertwiner g A B a b)) ≠ 0)
    (regC : wDet (wCross (intertwiner g (-B) (-A) a b)) ≠ 0) (N : ℕ) :
    Commute (openTransfer g A B N) (openTransfer g a b N) := by
  ext s t
  let Qm_w := wSwap (intertwiner g A B a b)
  let Qc_w := wCross (intertwiner g (-B) (-A) a b)
  let Qm := Qm_w.matrix
  let Qm_adj := (wAdj Qm_w).matrix
  let M := (wPT1 Qc_w).matrix
  let N_adj := (wPT1 (wAdj Qc_w)).matrix
  let LHS := ∑ m : Fin N → Spin,
    (doubleAux g A B N s m ⊗ₖ (1 : Matrix Spin Spin K)) * M *
      ((1 : Matrix Spin Spin K) ⊗ₖ doubleAux g a b N m t)
  let RHS := ∑ m : Fin N → Spin,
    ((1 : Matrix Spin Spin K) ⊗ₖ doubleAux g a b N s m) * M *
      (doubleAux g A B N m t ⊗ₖ (1 : Matrix Spin Spin K))
  have hre : Qm * LHS = RHS * Qm := reflection_equation left right N s t
  have htr := congrArg (fun X => (N_adj * Qm_adj * X).trace) hre
  have hleft : (N_adj * Qm_adj * (Qm * LHS)).trace =
      wDet Qm_w * (wDet Qc_w * (openTransfer g A B N * openTransfer g a b N) s t) := by
    rw [show N_adj * Qm_adj * (Qm * LHS) = N_adj * (Qm_adj * Qm) * LHS by simp only [Matrix.mul_assoc],
      wAdj_mul_wMatrix, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
    congr 1
    rw [show N_adj * LHS = ∑ m, N_adj * (doubleAux g A B N s m ⊗ₖ 1) * M *
          (1 ⊗ₖ doubleAux g a b N m t) by
          simp only [LHS, Finset.mul_sum, Matrix.mul_assoc],
      Matrix.trace_sum]
    have ht (m : Fin N → Spin) :
        (N_adj * (doubleAux g A B N s m ⊗ₖ 1) * M * (1 ⊗ₖ doubleAux g a b N m t)).trace =
          wDet Qc_w * ((doubleAux g A B N s m).trace * (doubleAux g a b N m t).trace) :=
      trace_closure_left Qc_w _ _
    simp_rw [ht]
    rw [← Finset.mul_sum]
    rfl
  have hright : (N_adj * Qm_adj * (RHS * Qm)).trace =
      wDet Qm_w * (wDet Qc_w * (openTransfer g a b N * openTransfer g A B N) s t) := by
    rw [Matrix.trace_mul_cycle',
      show Qm * (N_adj * Qm_adj * RHS) = (Qm * N_adj * Qm_adj) * RHS by simp only [Matrix.mul_assoc],
      show Qm * N_adj = N_adj * Qm from wMatrix_commute Qm_w (wPT1 (wAdj Qc_w)),
      Matrix.mul_assoc N_adj Qm Qm_adj, wMatrix_mul_adj, Matrix.mul_smul, Matrix.mul_one,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
    congr 1
    rw [show N_adj * RHS = ∑ m, N_adj * (1 ⊗ₖ doubleAux g a b N s m) * M *
          (doubleAux g A B N m t ⊗ₖ 1) by
          simp only [RHS, Finset.mul_sum, Matrix.mul_assoc],
      Matrix.trace_sum]
    have ht (m : Fin N → Spin) :
        (N_adj * (1 ⊗ₖ doubleAux g a b N s m) * M * (doubleAux g A B N m t ⊗ₖ 1)).trace =
          wDet Qc_w * ((doubleAux g a b N s m).trace * (doubleAux g A B N m t).trace) :=
      trace_closure_right Qc_w _ _
    simp_rw [ht]
    rw [← Finset.mul_sum]
    rfl
  rw [hleft, hright] at htr
  exact mul_left_cancel₀ regC (mul_left_cancel₀ regM htr)

end Reflection

/-! ### Formal-series commutativity for all `z ∈ ℂ` and `g² ≠ 1` -/

private theorem map_wDet {K L : Type*} [CommRing K] [CommRing L] (f : K →+* L) (w : Weights K) :
    f (wDet w) = wDet ⟨f w.parallel, f w.straight, f w.exchange, f w.pairFlip⟩ := by
  simp [wDet]

private theorem regM_twoSeries (g : ℂ) (A B a b : TwoSeries)
    (h1 : constantCoeff (constantCoeff A) = 1) (h2 : constantCoeff (constantCoeff B) = 0)
    (h3 : constantCoeff (constantCoeff a) = 1) (h4 : constantCoeff (constantCoeff b) = 0) :
    wDet (wSwap (intertwiner (C (C g)) A B a b)) ≠ 0 := by
  let eval : TwoSeries →+* ℂ := constantCoeff.comp constantCoeff
  intro hz
  have eq := congrArg eval hz
  rw [map_zero] at eq
  have hval : eval (wDet (wSwap (intertwiner (C (C g)) A B a b))) = -1 := by
    have : eval (intertwiner (C (C g)) A B a b).parallel = 1 ∧
        eval (intertwiner (C (C g)) A B a b).straight = 1 ∧
        eval (intertwiner (C (C g)) A B a b).exchange = 0 ∧
        eval (intertwiner (C (C g)) A B a b).pairFlip = 0 := by
      simp [intertwiner, eval, h1, h2, h3, h4]
    simp [wDet, wSwap, this.1, this.2.1, this.2.2.1, this.2.2.2]
  exact absurd (hval.symm.trans eq) (by norm_num)

private theorem regC_twoSeries (g z : ℂ) (generic : g ^ 2 ≠ 1) :
    wDet (wCross (intertwiner (C (C g)) (-C X) (-C (parallelSeries g z))
      (PowerSeries.map C (parallelSeries g z)) (PowerSeries.map C X))) ≠ 0 := by
  let eval : TwoSeries →+* Series := PowerSeries.map constantCoeff
  let A := parallelSeries g z
  intro hz
  have eq := congrArg eval hz
  rw [map_zero] at eq
  have eval_C (S : Series) : eval (C S) = C (constantCoeff S) := PowerSeries.map_C _ _
  have eval_mapC (S : Series) : eval (PowerSeries.map C S) = S := by
    ext k; simp [eval, coeff_map]
  have hfac : eval (wDet (wCross (intertwiner (C (C g)) (-C X) (-C A)
      (PowerSeries.map C A) (PowerSeries.map C X)))) =
      A ^ 4 * X ^ 6 * (A ^ 2 - 1) * (1 - (C g) ^ 2 * A ^ 2) := by
    have hA0 : constantCoeff A = 1 := parallelSeries_zero g z
    simp only [wDet, wCross, intertwiner, map_mul, map_sub, map_add, map_neg,
      map_pow, map_one, eval_C, eval_mapC, constantCoeff_C, constantCoeff_X, hA0,
      map_zero, neg_zero]
    ring
  rw [hfac] at eq
  have hA0_ne : A ≠ 0 := by
    intro h0; have := congrArg constantCoeff h0; simp [A, parallelSeries_zero] at this
  have hX : (X : Series) ^ 6 ≠ 0 := pow_ne_zero 6 PowerSeries.X_ne_zero
  have hA1 : A ^ 2 - 1 ≠ 0 := by
    intro h0
    have hsq : A ^ 2 = 1 := sub_eq_zero.mp h0
    have hc := spectral_onCurve g z
    dsimp [OnCurve] at hc
    rw [hsq] at hc
    have hc2 : (1 - C g ^ 2) * X ^ 2 = 2 * C z * A * X := by
      linear_combination hc
    have hz1 := congrArg (coeff 1) hc2
    have h2z : 2 * z = 0 := by
      have hl : coeff 1 ((1 - C g ^ 2) * X ^ 2) = 0 := by
        rw [coeff_mul_X_pow']
        simp
      have hr : coeff 1 (2 * C z * A * X) = 2 * z := by
        rw [show (2 : Series) * C z * A * X = (2 * C z * A) * X ^ 1 by ring,
          coeff_mul_X_pow']
        simp [coeff_zero_eq_constantCoeff_apply, A, parallelSeries_zero,
          show constantCoeff (2 : Series) = 2 by rw [show (2 : Series) = 1 + 1 by norm_num, map_add, map_one]; norm_num]
      exact hr.symm.trans (hz1.symm.trans hl)
    have hz0 : z = 0 := (mul_eq_zero.mp h2z).resolve_left two_ne_zero
    rw [hz0, map_zero, mul_zero, zero_mul, zero_mul] at hc2
    have hc2' := congrArg (coeff 2) hc2
    have hg1 : 1 - g ^ 2 = 0 := by
      simpa [coeff_mul_X_pow'] using hc2'
    exact generic (by linear_combination -hg1)
  have hAg : 1 - (C g) ^ 2 * A ^ 2 ≠ 0 := by
    intro h0
    have hc0 := congrArg constantCoeff h0
    simp only [map_sub, map_one, map_mul, map_pow, constantCoeff_C,
      show constantCoeff A = 1 from parallelSeries_zero g z, one_pow, mul_one, map_zero] at hc0
    exact generic (by linear_combination -hc0)
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 4 hA0_ne) hX) hA1) hAg eq

/-- All Taylor coefficients of the open double-row eight-vertex transfer matrix commute
pairwise for every `z ∈ ℂ` and `g² ≠ 1`. -/
theorem openTransferCoeff_commute (g z : ℂ) (generic : g ^ 2 ≠ 1) (N m n : ℕ) :
    Commute (openTransferCoeff g z N m) (openTransferCoeff g z N n) := by
  let left : Series →+* TwoSeries := C
  let right : Series →+* TwoSeries := PowerSeries.map (C : ℂ →+* Series)
  let A := parallelSeries g z
  have hc := spectral_onCurve g z
  have h1 := XYZZeroField.OnCurve.map left hc
  have h2 : OnCurve (left (C g)) (left (C z)) (right A) (right X) := by
    simpa [left, right, A] using XYZZeroField.OnCurve.map right hc
  have h := extractCommute (openTransfer (C g) A X N) (openTransfer (C g) A X N) (by
    rw [mapOpenTransfer, mapOpenTransfer]
    change Commute (openTransfer (left (C g)) (left A) (left X) N)
      (openTransfer (right (C g)) (right A) (right X) N)
    rw [show right (C g) = left (C g) by simp [left, right]]
    apply openTransfer_commute h1 h2
    · apply regM_twoSeries
      · simp [left, parallelSeries_zero]
      · simp [left]
      · change constantCoeff (constantCoeff (PowerSeries.map C A)) = 1
        rw [← coeff_zero_eq_constantCoeff_apply (PowerSeries.map C A), coeff_map,
          coeff_zero_eq_constantCoeff_apply, constantCoeff_C, parallelSeries_zero]
      · change constantCoeff (constantCoeff (PowerSeries.map C X)) = 0
        rw [← coeff_zero_eq_constantCoeff_apply (PowerSeries.map C X), coeff_map,
          coeff_zero_eq_constantCoeff_apply, constantCoeff_C, constantCoeff_X]
    · exact regC_twoSeries g z generic) m n
  simpa only [openTransferCoeff, openTransferSeries, XYZZeroField.coeff_matrixSeries] using h

/-! ### Logarithmic-derivative charges -/

/-- The invertible constant term `2 • 1` of `openTransferSeries`. -/
def twoUnit (N : ℕ) : (Op Spin (Fin N))ˣ where
  val := (2 : ℂ) • (1 : Op Spin (Fin N))
  inv := (1 / 2 : ℂ) • (1 : Op Spin (Fin N))
  val_inv := by rw [smul_mul_smul_comm, mul_one]; norm_num
  inv_val := by rw [smul_mul_smul_comm, mul_one]; norm_num

/-- Formal inverse of the open double-row transfer matrix series. -/
def openTransferInv (g z : ℂ) (N : ℕ) : OpSeries N :=
  PowerSeries.invOfUnit (openTransferSeries g z N) (twoUnit N)

theorem openTransfer_mul_inv (g z : ℂ) (N : ℕ) :
    openTransferSeries g z N * openTransferInv g z N = 1 :=
  PowerSeries.mul_invOfUnit _ _ (openTransferSeries_zero g z N)

theorem openTransfer_inv_mul (g z : ℂ) (N : ℕ) :
    openTransferInv g z N * openTransferSeries g z N = 1 :=
  PowerSeries.invOfUnit_mul _ _ (openTransferSeries_zero g z N)

/-- Formal logarithmic derivative `S_N'(X) * S_N(X)⁻¹`. -/
def openLogSeries (g z : ℂ) (N : ℕ) : OpSeries N :=
  physicalDerivative (openTransferSeries g z N) * openTransferInv g z N

/-- The `k`-th open-chain logarithmic-derivative charge. -/
def openCharge (g z : ℂ) (N k : ℕ) : Op Spin (Fin N) :=
  coeff k (openLogSeries g z N)

/-- Commutative subalgebra generated by the Taylor coefficients of `openTransferSeries`. -/
def openAlg (g z : ℂ) (N : ℕ) : Subalgebra ℂ (Op Spin (Fin N)) :=
  Algebra.adjoin ℂ (Set.range (openTransferCoeff g z N))

theorem openAlg_commute (g z : ℂ) (generic : g ^ 2 ≠ 1) (N : ℕ)
    {a b : Op Spin (Fin N)} (ha : a ∈ openAlg g z N) (hb : b ∈ openAlg g z N) :
    Commute a b := by
  have hgen (x : Op Spin (Fin N)) (hx : x ∈ Set.range (openTransferCoeff g z N)) :
      ∀ y ∈ openAlg g z N, Commute x y := by
    intro y hy
    refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ hy
    · rintro _ ⟨n, rfl⟩
      obtain ⟨m, rfl⟩ := hx
      exact openTransferCoeff_commute g z generic N m n
    · intro c; exact Algebra.commutes c x |>.symm
    · intro _ _ _ _ h1 h2; exact h1.add_right h2
    · intro _ _ _ _ h1 h2; exact h1.mul_right h2
  refine Algebra.adjoin_induction ?_ ?_ ?_ ?_ ha
  · exact fun x hx => hgen x hx b hb
  · intro c; exact Algebra.commutes c b
  · intro _ _ _ _ h1 h2; exact h1.add_left h2
  · intro _ _ _ _ h1 h2; exact h1.mul_left h2

theorem openTransferInv_coeff_mem (g z : ℂ) (N k : ℕ) :
    coeff k (openTransferInv g z N) ∈ openAlg g z N := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have heq := congrArg (coeff k) (openTransfer_mul_inv g z N)
    rw [coeff_mul, coeff_one] at heq
    have hsplit : ∑ p ∈ Finset.antidiagonal k,
        coeff p.1 (openTransferSeries g z N) * coeff p.2 (openTransferInv g z N) =
        (2 : ℂ) • coeff k (openTransferInv g z N) +
        ∑ p ∈ (Finset.antidiagonal k).erase (0, k),
          coeff p.1 (openTransferSeries g z N) * coeff p.2 (openTransferInv g z N) := by
      rw [← Finset.add_sum_erase _ _ (show (0, k) ∈ Finset.antidiagonal k by simp)]
      congr 1
      rw [coeff_zero_eq_constantCoeff_apply, openTransferSeries_zero, smul_mul_assoc, one_mul]
    rw [hsplit] at heq
    have hrest : ∑ p ∈ (Finset.antidiagonal k).erase (0, k),
        coeff p.1 (openTransferSeries g z N) * coeff p.2 (openTransferInv g z N) ∈ openAlg g z N := by
      refine Subalgebra.sum_mem _ fun p hp => ?_
      have hne : p ≠ (0, k) := (Finset.mem_erase.mp hp).1
      have hsum : p.1 + p.2 = k := Finset.mem_antidiagonal.mp (Finset.mem_erase.mp hp).2
      have hlt : p.2 < k := by
        by_contra hge
        have hp1 : p.1 = 0 := by omega
        have hp2 : p.2 = k := by omega
        exact hne (Prod.ext hp1 hp2)
      exact Subalgebra.mul_mem _ (Algebra.subset_adjoin ⟨p.1, rfl⟩) (ih p.2 hlt)
    have hgoal : coeff k (openTransferInv g z N) =
        (1 / 2 : ℂ) • ((if k = 0 then (1 : Op Spin (Fin N)) else 0) -
          ∑ p ∈ (Finset.antidiagonal k).erase (0, k),
            coeff p.1 (openTransferSeries g z N) * coeff p.2 (openTransferInv g z N)) := by
      have h2 : (2 : ℂ) • coeff k (openTransferInv g z N) =
          (if k = 0 then (1 : Op Spin (Fin N)) else 0) -
          ∑ p ∈ (Finset.antidiagonal k).erase (0, k),
            coeff p.1 (openTransferSeries g z N) * coeff p.2 (openTransferInv g z N) :=
        eq_sub_of_add_eq heq
      rw [← h2, smul_smul]
      norm_num
    rw [hgoal]
    refine Subalgebra.smul_mem _ (Subalgebra.sub_mem _ ?_ hrest) _
    split_ifs
    · exact Subalgebra.one_mem _
    · exact Subalgebra.zero_mem _

theorem openCharge_mem_alg (g z : ℂ) (N k : ℕ) :
    openCharge g z N k ∈ openAlg g z N := by
  rw [openCharge, openLogSeries, coeff_mul]
  refine Subalgebra.sum_mem _ fun p _ => ?_
  rw [coeff_physicalDerivative]
  have h1 : coeff (p.1 + 1) (openTransferSeries g z N) ∈ openAlg g z N :=
    Algebra.subset_adjoin (s := Set.range (openTransferCoeff g z N)) ⟨p.1 + 1, rfl⟩
  exact Subalgebra.mul_mem _ (Subalgebra.nsmul_mem _ h1 _)
    (openTransferInv_coeff_mem g z N p.2)

/-- All open-chain logarithmic-derivative charges commute pairwise for `g² ≠ 1`. -/
theorem openCharge_commute (g z : ℂ) (generic : g ^ 2 ≠ 1) (N m n : ℕ) :
    Commute (openCharge g z N m) (openCharge g z N n) :=
  openAlg_commute g z generic N (openCharge_mem_alg g z N m) (openCharge_mem_alg g z N n)

/-- For `g = 0`, every open-chain charge preserves total spin. -/
theorem openCharge_neutral (z : ℂ) (N k : ℕ) :
    openCharge 0 z N k ∈ neutralSubalgebra N := by
  have hle : openAlg 0 z N ≤ neutralSubalgebra N :=
    Algebra.adjoin_le fun _ ⟨r, hr⟩ => hr ▸ openTransferCoeff_neutral z N r
  exact hle (openCharge_mem_alg 0 z N k)

/-- For `g = 0`, every open-chain charge commutes with the total longitudinal field `∑ Z_j`. -/
theorem openCharge_commute_totalZ (z : ℂ) (N k : ℕ) :
    Commute (∑ j : Fin N, Op.site (Pauli.matrix .Z) j) (openCharge 0 z N k) :=
  neutral_commute_totalZ (openCharge_neutral z N k)

private def starOpSeries {N : ℕ} (F : OpSeries N) : OpSeries N :=
  mk fun k => (coeff k F).conjTranspose

@[simp] private theorem coeff_starOpSeries {N : ℕ} (F : OpSeries N) (k : ℕ) :
    coeff k (starOpSeries F) = (coeff k F).conjTranspose := coeff_mk _ _

private theorem starOpSeries_mul {N : ℕ} (F G : OpSeries N) :
    starOpSeries (F * G) = starOpSeries G * starOpSeries F := by
  ext k s t
  simp only [coeff_starOpSeries, coeff_mul, Matrix.conjTranspose_sum,
    Matrix.conjTranspose_mul, Matrix.sum_apply]
  rw [← Finset.Nat.sum_antidiagonal_swap]
  rfl

private theorem starOpSeries_one {N : ℕ} :
    starOpSeries (1 : OpSeries N) = 1 := by
  ext k s t
  by_cases hk : k = 0
  · simp [coeff_one, hk, Matrix.one_apply, eq_comm]
  · simp [coeff_one, hk]

private theorem starOpSeries_deriv {N : ℕ} (F : OpSeries N) :
    starOpSeries (physicalDerivative F) = physicalDerivative (starOpSeries F) := by
  ext k s t
  simp only [coeff_starOpSeries, coeff_physicalDerivative, Matrix.conjTranspose_apply,
    Matrix.smul_apply]
  exact star_nsmul _ _

/-- For real couplings `(g, z)` with `g² ≠ 1`, every open-chain charge is Hermitian. -/
theorem openCharge_isHermitian (g z : ℝ) (generic : (g : ℂ) ^ 2 ≠ 1) (N k : ℕ) :
    (openCharge (g : ℂ) (z : ℂ) N k).IsHermitian := by
  have hS : starOpSeries (openTransferSeries (g : ℂ) (z : ℂ) N) =
      openTransferSeries (g : ℂ) (z : ℂ) N := by
    apply PowerSeries.ext
    intro r
    rw [coeff_starOpSeries]
    exact openTransferCoeff_isHermitian g z N r
  have hInv : starOpSeries (openTransferInv (g : ℂ) (z : ℂ) N) =
      openTransferInv (g : ℂ) (z : ℂ) N := by
    have h := congrArg starOpSeries (openTransfer_mul_inv (g : ℂ) (z : ℂ) N)
    rw [starOpSeries_mul, hS, starOpSeries_one] at h
    calc starOpSeries (openTransferInv (g : ℂ) (z : ℂ) N)
        = starOpSeries (openTransferInv (g : ℂ) (z : ℂ) N) *
            (openTransferSeries (g : ℂ) (z : ℂ) N * openTransferInv (g : ℂ) (z : ℂ) N) := by
            rw [openTransfer_mul_inv, mul_one]
      _ = openTransferInv (g : ℂ) (z : ℂ) N := by
            rw [← mul_assoc, h, one_mul]
  have hcomm : openTransferInv (g : ℂ) (z : ℂ) N *
        physicalDerivative (openTransferSeries (g : ℂ) (z : ℂ) N) =
      physicalDerivative (openTransferSeries (g : ℂ) (z : ℂ) N) *
        openTransferInv (g : ℂ) (z : ℂ) N := by
    apply PowerSeries.ext
    intro r
    rw [coeff_mul, coeff_mul, ← Finset.Nat.sum_antidiagonal_swap]
    refine Finset.sum_congr rfl fun p _ => ?_
    dsimp only [Prod.swap]
    have h1 : coeff p.2 (openTransferInv (g : ℂ) (z : ℂ) N) ∈ openAlg (g : ℂ) (z : ℂ) N :=
      openTransferInv_coeff_mem _ _ _ _
    have h2 : coeff p.1 (physicalDerivative (openTransferSeries (g : ℂ) (z : ℂ) N)) ∈
        openAlg (g : ℂ) (z : ℂ) N := by
      rw [coeff_physicalDerivative]
      exact Subalgebra.nsmul_mem _
        (Algebra.subset_adjoin (s := Set.range (openTransferCoeff (g : ℂ) (z : ℂ) N)) ⟨p.1 + 1, rfl⟩) _
    exact (openAlg_commute (g : ℂ) (z : ℂ) generic N h1 h2).eq
  change (coeff k (openLogSeries (g : ℂ) (z : ℂ) N)).conjTranspose =
    coeff k (openLogSeries (g : ℂ) (z : ℂ) N)
  rw [← coeff_starOpSeries, openLogSeries, starOpSeries_mul, hInv, starOpSeries_deriv, hS, hcomm]

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin
