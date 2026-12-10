module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.FormalLog
import Mathlib.Tactic.Ring

/-! Exact hopping amplitudes of the rational transfer on single-flip configurations. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

/-- Spin down at one lattice site in the spin-up vacuum. -/
def oneFlip {N : ℕ} (i : Fin N) : Fin N → Spin := fun j => if j = i then 1 else 0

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
    vertex u 0 0 = diag (u + 1) u ∧ vertex u 1 1 = diag u (u + 1) ∧
    vertex u 1 0 = up 1 ∧ vertex u 0 1 = down 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [vertex]

private theorem tail_first (N : ℕ) : Fin.tail (oneFlip (0 : Fin (N + 1))) = vac N := by
  funext j
  simp [Fin.tail, oneFlip]

private theorem tail_later {N : ℕ} (j : Fin N) : Fin.tail (oneFlip j.succ) = oneFlip j := by
  funext k
  simp [Fin.tail, oneFlip]

private theorem head_later {N : ℕ} (j : Fin N) : oneFlip j.succ 0 = 0 := by
  simp [oneFlip, Ne.symm j.succ_ne_zero]

private theorem vacuum_row (N : ℕ) (u : ℂ) :
    rowMonodromy u N (vac N) (vac N) = diag ((u + 1) ^ N) (u ^ N) := by
  induction N with
  | zero =>
    ext i j; fin_cases i <;> fin_cases j <;> simp [rowMonodromy]
  | succ N ih =>
    change vertex u 0 0 * rowMonodromy u N (vac N) (vac N) = _
    rw [(vertices u).1, ih, diag_mul, pow_succ', pow_succ']

private theorem one_end {N : ℕ} (u : ℂ) (i : Fin N) :
    rowMonodromy u N (oneFlip i) (vac N) = up ((u + 1) ^ i.val * u ^ (N - 1 - i.val)) ∧
    rowMonodromy u N (vac N) (oneFlip i) = down (u ^ i.val * (u + 1) ^ (N - 1 - i.val)) := by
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
      diag (u * (u + 1) ^ (N - 1)) ((u + 1) * u ^ (N - 1)) := by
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
      diag (u ^ (j.val - i.val - 1) * (u + 1) ^ (i.val + (N - 1 - j.val))) 0 ∧
    rowMonodromy u N (oneFlip j) (oneFlip i) =
      diag 0 ((u + 1) ^ (j.val - i.val - 1) * u ^ (i.val + (N - 1 - j.val))) := by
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
    transfer N u (oneFlip i) (oneFlip i) = u * (u + 1) ^ (N - 1) + (u + 1) * u ^ (N - 1) := by
  simp [transfer, diagonal_row, Matrix.trace, Fin.sum_univ_two]

/-- Both hopping orientations on a ring. The complementary arc changes the power of u. -/
theorem oneFlip_hopping {N : ℕ} (u : ℂ) (i j : Fin N) (h : i < j) :
    transfer N u (oneFlip i) (oneFlip j) =
      u ^ (j.val - i.val - 1) * (u + 1) ^ (i.val + (N - 1 - j.val)) ∧
    transfer N u (oneFlip j) (oneFlip i) =
      (u + 1) ^ (j.val - i.val - 1) * u ^ (i.val + (N - 1 - j.val)) := by
  simp [transfer, (hopping_row u i j h).1, (hopping_row u i j h).2, Matrix.trace, Fin.sum_univ_two]

private theorem separated_not_in_block {N k m : ℕ} (hm : m ≤ N) (hk : m ≤ k)
    (s i j : Fin N) (ij : i < j) (far : k ≤ j.val - i.val) (back : k ≤ N - (j.val - i.val))
    (a b : Fin m) (ha : Chain.shift s hm a = i) (hb : Chain.shift s hm b = j) : False := by
  have wrap (v : Fin m) : (s.val + v.val) % N =
      if s.val + v.val < N then s.val + v.val else s.val + v.val - N := by
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by have := s.isLt; have := v.isLt; omega)]
  have ea := congrArg Fin.val ha
  have eb := congrArg Fin.val hb
  simp only [Chain.shift_apply, Chain.offset_val, wrap] at ea eb
  have ai := a.isLt
  have bi := b.isLt
  have ordered : i.val < j.val := ij
  split_ifs at ea eb <;> omega

/-- A nonzero hop between two single-flip states rules out range k whenever neither
cyclic arc is shorter than k. It applies to arbitrary position-dependent local terms. -/
theorem oneFlip_entry_zero_of_local {N k : ℕ} (i j : Fin N) (ij : i < j)
    (far : k ≤ j.val - i.val) (back : k ≤ N - (j.val - i.val)) {A : Op Spin (Fin N)}
    (bounded : A ∈ Chain.rangeLE Spin .periodic N k) : A (oneFlip i) (oneFlip j) = 0 := by
  have hi : oneFlip i i ≠ oneFlip j i := by simp [oneFlip, ij.ne]
  have hj : oneFlip i j ≠ oneFlip j j := by simp [oneFlip, ij.ne']
  have diff : oneFlip i ≠ oneFlip j := fun eq => hi (congrFun eq i)
  induction bounded using Submodule.span_induction with
  | mem M mem =>
    rcases mem with rfl | ⟨m, hm, hk, s, _, L, rfl⟩
    · simp [diff]
    · rw [Op.embed_apply]
      apply ite_eq_right
      intro off
      have inside (x : Fin N) (hx : oneFlip i x ≠ oneFlip j x) :
          ∃ a : Fin m, Chain.shift s hm a = x := by
        by_contra absent
        exact hx (off x (not_exists.mp absent))
      obtain ⟨a, ha⟩ := inside i hi
      obtain ⟨b, hb⟩ := inside j hj
      exact separated_not_in_block hm hk s i j ij far back a b ha hb
  | zero => rfl
  | add A B _ _ ha hb => simp [Matrix.add_apply, ha, hb]
  | smul a A _ ha => simp [Matrix.smul_apply, ha]

/-- Right normalization rotates the column's flipped spin one site forward. -/
theorem normalized_oneFlip_eval {N : ℕ} (u : ℂ) (i j : Fin N) :
    (normalizedPolynomial N (oneFlip i) (oneFlip j)).eval u =
      transfer N u (oneFlip i) (oneFlip (finRotate N j)) := by
  have eq := congrFun (congrFun (normalizedPolynomial_eval N u) (oneFlip i)) (oneFlip j)
  rw [transfer_zero_inv N j.pos] at eq
  unfold sitePermutation Equiv.Perm.permMatrix at eq
  rw [PEquiv.mul_toMatrix_toPEquiv] at eq
  convert eq using 1
  · rfl
  change _ = transfer N u (oneFlip i) (oneFlip j ∘ (finRotate N).symm)
  congr 1
  funext k
  simp only [oneFlip, Function.comp_apply, Equiv.symm_apply_eq]

/-- On an interior forward arc, the normalized transfer entry has precisely the
displayed order of vanishing. The coefficient at that order is one. -/
theorem normalized_oneFlip_forward {N : ℕ} (i j : Fin (N + 1)) (h : i ≤ j) (last : j.val < N) :
    normalizedPolynomial (N + 1) (oneFlip i) (oneFlip j) =
      Polynomial.X ^ (j.val - i.val) *
        (Polynomial.X + 1) ^ (i.val + (N - 1 - j.val)) := by
  apply Polynomial.funext
  intro u
  let next : Fin (N + 1) := ⟨j.val + 1, by omega⟩
  have r : finRotate (N + 1) j = next := finRotate_of_lt last
  have lt : i < next := by change i.val < j.val + 1; change i.val ≤ j.val at h; omega
  rw [normalized_oneFlip_eval, r, (oneFlip_hopping u i next lt).1]
  have e : next.val - i.val - 1 = j.val - i.val := by dsimp [next]; omega
  have f : N - next.val = N - 1 - j.val := by dsimp [next]; omega
  simp [e, f]

/-- For every positive order on a sufficiently large ring, the corresponding normalized
transfer coefficient has a nonzero hop beyond the range of every k-site operator. -/
theorem transferCoeff_not_mem_range {N k : ℕ} (hk : 0 < k) (hN : 2 * k < N) :
    transferCoeff N k ∉ Chain.rangeLE Spin .periodic N k := by
  obtain ⟨N, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  let j : Fin (N + 1) := ⟨k, by omega⟩
  have poly := normalized_oneFlip_forward (0 : Fin (N + 1)) j (Fin.zero_le _) (by change k < N; omega)
  have entry : transferCoeff (N + 1) k (oneFlip 0) (oneFlip j) = 1 := by
    change (normalizedPolynomial _ _ _).coeff k = 1
    rw [poly]
    simp [j, Polynomial.coeff_X_pow_mul', Polynomial.coeff_zero_eq_eval_zero]
  intro localQ
  have zero := oneFlip_entry_zero_of_local (0 : Fin (N + 1)) j (show 0 < k from hk)
    (show k ≤ k - 0 by omega) (show k ≤ N + 1 - (k - 0) by omega) localQ
  exact one_ne_zero (entry.symm.trans zero)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
