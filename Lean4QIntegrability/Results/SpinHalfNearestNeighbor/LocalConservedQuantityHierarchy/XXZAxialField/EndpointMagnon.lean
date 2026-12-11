module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Endpoint
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.OneMagnon

/-! Single-flip matrix elements of the negative-endpoint additive transfer.
The two orientations put the antiparallel weight on complementary arcs of the ring. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint

open XXX (Spin Aux oneFlip)

private noncomputable def rowMonodromy (u : ℂ) : (N : ℕ) → (Fin N → Spin) → (Fin N → Spin) → Aux
  | 0, _, _ => 1
  | N + 1, s, t => vertex u (s 0) (t 0) * rowMonodromy u N (Fin.tail s) (Fin.tail t)

private theorem row_eq_product (N : ℕ) (u : ℂ) (s t : Fin N → Spin) :
    rowMonodromy u N s t = (List.ofFn fun i => vertex u (s i) (t i)).prod := by
  induction N with
  | zero => simp [rowMonodromy]
  | succ N ih => rw [rowMonodromy, List.ofFn_succ, List.prod_cons, ih]; rfl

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

private theorem up_diag (x y : ℂ) : up 1 * diag x y = up y := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem down_diag (x y : ℂ) : down 1 * diag x y = down x := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem up_down (v : ℂ) : up 1 * down v = diag v 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem down_up (v : ℂ) : down 1 * up v = diag 0 v := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

private theorem vertices (u : ℂ) :
    vertex u 0 0 = diag (1 - u) u ∧ vertex u 1 1 = diag u (1 - u) ∧
    vertex u 1 0 = up 1 ∧ vertex u 0 1 = down 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vertex, weights]

private theorem tail_first (N : ℕ) : Fin.tail (oneFlip (0 : Fin (N + 1))) = vac N := by
  funext j
  simp [Fin.tail, oneFlip]

private theorem tail_later {N : ℕ} (j : Fin N) : Fin.tail (oneFlip j.succ) = oneFlip j := by
  funext k
  simp [Fin.tail, oneFlip]

private theorem head_later {N : ℕ} (j : Fin N) : oneFlip j.succ 0 = 0 := by
  simp [oneFlip, Ne.symm j.succ_ne_zero]

private theorem vacuum_row (N : ℕ) (u : ℂ) :
    rowMonodromy u N (vac N) (vac N) = diag ((1 - u) ^ N) (u ^ N) := by
  induction N with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [rowMonodromy]
  | succ N ih =>
    change vertex u 0 0 * rowMonodromy u N (vac N) (vac N) = _
    rw [(vertices u).1, ih, diag_mul, pow_succ', pow_succ']

private theorem one_end {N : ℕ} (u : ℂ) (i : Fin N) :
    rowMonodromy u N (oneFlip i) (vac N) = up ((1 - u) ^ i.val * u ^ (N - 1 - i.val)) ∧
    rowMonodromy u N (vac N) (oneFlip i) = down (u ^ i.val * (1 - u) ^ (N - 1 - i.val)) := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · change vertex u 1 0 * rowMonodromy u N (Fin.tail (oneFlip 0)) (vac N) = _ ∧
        vertex u 0 1 * rowMonodromy u N (vac N) (Fin.tail (oneFlip 0)) = _
      rw [tail_first, vacuum_row, (vertices u).2.2.1, (vertices u).2.2.2, up_diag, down_diag]
      simp
    · have h := ih j
      change vertex u (oneFlip j.succ 0) 0 * rowMonodromy u N (Fin.tail (oneFlip j.succ)) (vac N) = _ ∧
        vertex u 0 (oneFlip j.succ 0) * rowMonodromy u N (vac N) (Fin.tail (oneFlip j.succ)) = _
      rw [head_later, tail_later, (vertices u).1, h.1, h.2, diag_up, diag_down]
      simp only [Fin.val_succ, Nat.add_sub_cancel, pow_succ', show N - (j.val + 1) = N - 1 - j.val by omega,
        mul_assoc, and_self]

private theorem diagonal_row {N : ℕ} (u : ℂ) (i : Fin N) :
    rowMonodromy u N (oneFlip i) (oneFlip i) =
      diag (u * (1 - u) ^ (N - 1)) ((1 - u) * u ^ (N - 1)) := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [rowMonodromy, tail_first, show oneFlip (0 : Fin (N + 1)) 0 = 1 by simp [oneFlip],
        (vertices u).2.1, vacuum_row]
    · rw [rowMonodromy, head_later, tail_later, (vertices u).1, ih, diag_mul]
      have size : N = (N - 1) + 1 := by have := j.isLt; omega
      simp only [Nat.add_sub_cancel]
      conv_rhs => rw [size, pow_succ']
      congr 1 <;> ring

private theorem hopping_row {N : ℕ} (u : ℂ) (i j : Fin N) (h : i < j) :
    rowMonodromy u N (oneFlip i) (oneFlip j) =
      diag (u ^ (j.val - i.val - 1) * (1 - u) ^ (i.val + (N - 1 - j.val))) 0 ∧
    rowMonodromy u N (oneFlip j) (oneFlip i) =
      diag 0 ((1 - u) ^ (j.val - i.val - 1) * u ^ (i.val + (N - 1 - j.val))) := by
  induction N with
  | zero => exact Fin.elim0 i
  | succ N ih =>
    revert h
    refine Fin.cases ?_ (fun k => ?_) i
    · refine Fin.cases (by simp) (fun l _ => ?_) j
      rw [rowMonodromy, rowMonodromy, head_later, tail_first, tail_later,
        show oneFlip (0 : Fin (N + 1)) 0 = 1 by simp [oneFlip],
        (vertices u).2.2.1, (vertices u).2.2.2, (one_end u l).1, (one_end u l).2, up_down, down_up]
      simp only [Fin.val_zero, Fin.val_succ, Nat.sub_zero, Nat.add_sub_cancel, zero_add,
        show N - (l.val + 1) = N - 1 - l.val by omega, and_self]
    · refine Fin.cases (by simp) (fun l h => ?_) j
      obtain ⟨forward, backward⟩ := ih k l (Fin.succ_lt_succ_iff.mp h)
      rw [rowMonodromy, rowMonodromy, head_later, head_later, tail_later, tail_later,
        (vertices u).1, forward, backward, diag_mul, diag_mul]
      have tail : N - (l.val + 1) = N - 1 - l.val := by omega
      have exp : k.val + 1 + (N - 1 - l.val) = k.val + (N - 1 - l.val) + 1 := by omega
      simp only [Fin.val_succ, Nat.add_sub_cancel, Nat.add_sub_add_right, tail, exp, pow_succ',
        mul_zero, mul_left_comm, and_self]

/-- Diagonal transfer entry of a single flipped spin. -/
theorem oneFlip_diagonal {N : ℕ} (u : ℂ) (i : Fin N) :
    transfer N u (oneFlip i) (oneFlip i) = u * (1 - u) ^ (N - 1) + (1 - u) * u ^ (N - 1) := by
  simp [transfer, ← row_eq_product, diagonal_row, Matrix.trace, Fin.sum_univ_two]

/-- Both hopping orientations on a ring. The complementary arc changes the power of u. -/
theorem oneFlip_hopping {N : ℕ} (u : ℂ) (i j : Fin N) (h : i < j) :
    transfer N u (oneFlip i) (oneFlip j) =
      u ^ (j.val - i.val - 1) * (1 - u) ^ (i.val + (N - 1 - j.val)) ∧
    transfer N u (oneFlip j) (oneFlip i) =
      (1 - u) ^ (j.val - i.val - 1) * u ^ (i.val + (N - 1 - j.val)) := by
  simp [transfer, ← row_eq_product, (hopping_row u i j h).1, (hopping_row u i j h).2, Matrix.trace, Fin.sum_univ_two]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint
