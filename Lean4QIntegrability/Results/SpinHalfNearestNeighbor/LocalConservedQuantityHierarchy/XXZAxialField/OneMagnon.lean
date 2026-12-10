module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Transfer
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.OneMagnon

/-! Exact single-spin entries of the finite six-vertex transfer, also at singular weights. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin Aux oneFlip)

/-- Weight of a vertex with equal auxiliary and physical spins. -/
def parallelWeight (q z : ℂ) : ℂ := q ^ 2 * z ^ 2 - 1

/-- Weight for two unequal spins that retain their sites. -/
def antiparallelWeight (q z : ℂ) : ℂ := q * (z ^ 2 - 1)

/-- Weight for exchanging two unequal spins. -/
def exchangeWeight (q z : ℂ) : ℂ := (q ^ 2 - 1) * z

private abbrev vac (N : ℕ) : Fin N → Spin := fun _ => 0
private abbrev diag (x y : ℂ) : Aux := !![x, 0; 0, y]
private abbrev up (x : ℂ) : Aux := !![0, x; 0, 0]
private abbrev down (x : ℂ) : Aux := !![0, 0; x, 0]

private theorem diag_mul (x y a b : ℂ) : diag x y * diag a b = diag (x * a) (y * b) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem diag_up (x y a : ℂ) : diag x y * up a = up (x * a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem diag_down (x y a : ℂ) : diag x y * down a = down (y * a) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem up_diag (c x y : ℂ) : up c * diag x y = up (c * y) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem down_diag (c x y : ℂ) : down c * diag x y = down (c * x) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem up_down (c v : ℂ) : up c * down v = diag (c * v) 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem down_up (c v : ℂ) : down c * up v = diag 0 (c * v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem vertices (q z : ℂ) :
    vertex q z 0 0 = diag (parallelWeight q z) (antiparallelWeight q z) ∧
    vertex q z 1 1 = diag (antiparallelWeight q z) (parallelWeight q z) ∧
    vertex q z 1 0 = up (exchangeWeight q z) ∧ vertex q z 0 1 = down (exchangeWeight q z) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [vertex, parallelWeight, antiparallelWeight, exchangeWeight]

private theorem tail_first (N : ℕ) : Fin.tail (oneFlip (0 : Fin (N + 1))) = vac N := by
  funext j
  simp [Fin.tail, oneFlip]

private theorem tail_later {N : ℕ} (j : Fin N) : Fin.tail (oneFlip j.succ) = oneFlip j := by
  funext k
  simp [Fin.tail, oneFlip]

private theorem head_later {N : ℕ} (j : Fin N) : oneFlip j.succ 0 = 0 := by
  simp [oneFlip, Ne.symm j.succ_ne_zero]

private theorem vacuum_row (N : ℕ) (q z : ℂ) :
    rowMonodromy q z N (vac N) (vac N) = diag (parallelWeight q z ^ N) (antiparallelWeight q z ^ N) := by
  induction N with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [rowMonodromy]
  | succ N ih =>
    change vertex q z 0 0 * rowMonodromy q z N (vac N) (vac N) = _
    rw [(vertices q z).1, ih, diag_mul, pow_succ', pow_succ']

private theorem one_end {N : ℕ} (q z : ℂ) (i : Fin N) :
    rowMonodromy q z N (oneFlip i) (vac N) =
      up (exchangeWeight q z * parallelWeight q z ^ i.val * antiparallelWeight q z ^ (N - 1 - i.val)) ∧
    rowMonodromy q z N (vac N) (oneFlip i) =
      down (exchangeWeight q z * antiparallelWeight q z ^ i.val * parallelWeight q z ^ (N - 1 - i.val)) := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change vertex q z 1 0 * rowMonodromy q z N (Fin.tail (oneFlip 0)) (vac N) = _ ∧
        vertex q z 0 1 * rowMonodromy q z N (vac N) (Fin.tail (oneFlip 0)) = _
      rw [tail_first, vacuum_row, (vertices q z).2.2.1, (vertices q z).2.2.2, up_diag, down_diag]
      simp
    · have h := ih j
      change vertex q z (oneFlip j.succ 0) 0 * rowMonodromy q z N (Fin.tail (oneFlip j.succ)) (vac N) = _ ∧
        vertex q z 0 (oneFlip j.succ 0) * rowMonodromy q z N (vac N) (Fin.tail (oneFlip j.succ)) = _
      rw [head_later, tail_later, (vertices q z).1, h.1, h.2, diag_up, diag_down]
      simp only [Fin.val_succ, Nat.add_sub_cancel, pow_succ', show N - (j.val + 1) = N - 1 - j.val by omega,
        mul_assoc]
      constructor <;> congr 1 <;> ring

private theorem diagonal_row {N : ℕ} (q z : ℂ) (i : Fin N) :
    rowMonodromy q z N (oneFlip i) (oneFlip i) =
      diag (antiparallelWeight q z * parallelWeight q z ^ (N - 1))
        (parallelWeight q z * antiparallelWeight q z ^ (N - 1)) := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [rowMonodromy, tail_first, show oneFlip (0 : Fin (N + 1)) 0 = 1 by simp [oneFlip],
        (vertices q z).2.1, vacuum_row]
    · rw [rowMonodromy, head_later, tail_later, (vertices q z).1, ih, diag_mul]
      have size : N = (N - 1) + 1 := by have := j.isLt; omega
      simp only [Nat.add_sub_cancel]
      conv_rhs => rw [size, pow_succ']
      congr 1 <;> ring

private theorem hopping_row {N : ℕ} (q z : ℂ) (i j : Fin N) (h : i < j) :
    rowMonodromy q z N (oneFlip i) (oneFlip j) =
      diag (exchangeWeight q z ^ 2 * antiparallelWeight q z ^ (j.val - i.val - 1) *
        parallelWeight q z ^ (i.val + (N - 1 - j.val))) 0 ∧
    rowMonodromy q z N (oneFlip j) (oneFlip i) =
      diag 0 (exchangeWeight q z ^ 2 * parallelWeight q z ^ (j.val - i.val - 1) *
        antiparallelWeight q z ^ (i.val + (N - 1 - j.val))) := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    revert h
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases (by simp) (fun l _ => ?_) j
      rw [rowMonodromy, rowMonodromy, head_later, tail_first, tail_later,
        show oneFlip (0 : Fin (N + 1)) 0 = 1 by simp [oneFlip],
        (vertices q z).2.2.1, (vertices q z).2.2.2, (one_end q z l).1, (one_end q z l).2, up_down, down_up]
      simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.add_sub_cancel, zero_add,
        show N - (l.val + 1) = N - 1 - l.val by omega]
      constructor <;> congr 1 <;> ring
    · refine Fin.cases (by simp) (fun l h => ?_) j
      obtain ⟨forward, backward⟩ := ih k l (Fin.succ_lt_succ_iff.mp h)
      rw [rowMonodromy, rowMonodromy, head_later, head_later, tail_later, tail_later,
        (vertices q z).1, forward, backward, diag_mul, diag_mul]
      have tail : N - (l.val + 1) = N - 1 - l.val := by omega
      have exp : k.val + 1 + (N - 1 - l.val) = k.val + (N - 1 - l.val) + 1 := by omega
      simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.add_sub_add_right, tail, exp, pow_succ',
        mul_zero, mul_left_comm, and_self]

/-- Diagonal transfer entry of a single flipped spin. -/
theorem oneFlip_diagonal {N : ℕ} (q z : ℂ) (i : Fin N) :
    transfer q N z (oneFlip i) (oneFlip i) =
      antiparallelWeight q z * parallelWeight q z ^ (N - 1) +
      parallelWeight q z * antiparallelWeight q z ^ (N - 1) := by
  simp [transfer, diagonal_row, Matrix.trace, Fin.sum_univ_two]

/-- Both oriented arcs of the periodic chain contribute exactly two spin exchanges. -/
theorem oneFlip_hopping {N : ℕ} (q z : ℂ) (i j : Fin N) (h : i < j) :
    transfer q N z (oneFlip i) (oneFlip j) =
      exchangeWeight q z ^ 2 * antiparallelWeight q z ^ (j.val - i.val - 1) *
        parallelWeight q z ^ (i.val + (N - 1 - j.val)) ∧
    transfer q N z (oneFlip j) (oneFlip i) =
      exchangeWeight q z ^ 2 * parallelWeight q z ^ (j.val - i.val - 1) *
        antiparallelWeight q z ^ (i.val + (N - 1 - j.val)) := by
  simp [transfer, (hopping_row q z i j h).1, (hopping_row q z i j h).2, Matrix.trace, Fin.sum_univ_two]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
