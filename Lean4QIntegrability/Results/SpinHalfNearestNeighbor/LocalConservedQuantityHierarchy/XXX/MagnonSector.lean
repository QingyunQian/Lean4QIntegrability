module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.OneMagnon

/-! The transfer preserves the single-flip sector; products can be computed inside it. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

private def spinCount {N : ℕ} (s : Fin N → Spin) : ℕ := ∑ i, (s i).val

private theorem vertex_ice (u : ℂ) (s t a b : Spin) (ne : vertex u s t a b ≠ 0) :
    a.val + s.val = b.val + t.val := by
  by_cases d : a = b ∧ s = t
  · rw [d.1, d.2]
  by_cases x : a = t ∧ s = b
  · rw [x.1, x.2, add_comm]
  exact (ne (by simp [vertex, d, x])).elim

private theorem row_ice (N : ℕ) (u : ℂ) (s t : Fin N → Spin) (a b : Spin)
    (ne : rowMonodromy u N s t a b ≠ 0) : a.val + spinCount s = b.val + spinCount t := by
  induction N generalizing a with
  | zero =>
    by_cases h : a = b
    · simp [h, spinCount]
    · exact (ne (by simp [rowMonodromy, h])).elim
  | succ N ih =>
    rw [rowMonodromy, Matrix.mul_apply] at ne
    obtain ⟨m, _, nonzero⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    obtain ⟨v, w⟩ := mul_ne_zero_iff.mp nonzero
    have vertexSum := vertex_ice u (s 0) (t 0) a m v
    have tail := ih (Fin.tail s) (Fin.tail t) m w
    simp only [spinCount, Fin.sum_univ_succ, Fin.tail] at tail ⊢
    omega

private theorem transfer_ice (N : ℕ) (u : ℂ) (s t : Fin N → Spin) (ne : transfer N u s t ≠ 0) :
    spinCount s = spinCount t := by
  change ∑ a, rowMonodromy u N s t a a ≠ 0 at ne
  obtain ⟨a, _, inner⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
  exact Nat.add_left_cancel (row_ice N u s t a a inner)

private theorem normalized_eval {N : ℕ} (hN : 0 < N) (u : ℂ) (s t : Fin N → Spin) :
    (normalizedPolynomial N s t).eval u = transfer N u s (t ∘ (finRotate N).symm) := by
  have eq := congrFun (congrFun (normalizedPolynomial_eval N u) s) t
  rw [transfer_zero_inv N hN] at eq
  unfold sitePermutation Equiv.Perm.permMatrix at eq
  rw [PEquiv.mul_toMatrix_toPEquiv] at eq
  exact eq

private theorem spinCount_oneFlip {N : ℕ} (i : Fin N) : spinCount (oneFlip i) = 1 := by
  simp [spinCount, oneFlip, apply_ite Fin.val]

private theorem oneFlip_of_count {N : ℕ} (s : Fin N → Spin) (hs : spinCount s = 1) :
    ∃ i, s = oneFlip i := by
  let down := Finset.univ.filter fun i => s i = 1
  have count : down.card = spinCount s := by
    change (Finset.univ.filter fun i => s i = 1).card = ∑ i, (s i).val
    calc
      _ = ∑ i, if s i = 1 then 1 else (0 : ℕ) := by simp
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        generalize s i = v
        fin_cases v <;> decide
  obtain ⟨i, eq⟩ := Finset.card_eq_one.mp (count.trans hs)
  refine ⟨i, funext fun j => ?_⟩
  have mem : s j = 1 ↔ j = i := by
    simpa [down] using congrArg (fun S : Finset (Fin N) => j ∈ S) eq
  by_cases ji : j = i
  · simpa only [oneFlip, ite_eq_left ji] using mem.mpr ji
  · have ne := mt mem.mp ji
    generalize e : s j = v at *
    fin_cases v <;> simp_all [oneFlip]

/-- Only one-flip intermediate configurations contribute to products starting in
the one-flip sector. -/
def preservesOneFlip {N : ℕ} (A : Op Spin (Fin N)) : Prop :=
  ∀ i t, (∀ j : Fin N, t ≠ oneFlip j) → A (oneFlip i) t = 0

theorem transferCoeff_preservesOneFlip (N k : ℕ) : preservesOneFlip (transferCoeff N k) := by
  intro i t outside
  have poly : normalizedPolynomial N (oneFlip i) t = 0 := by
    apply Polynomial.funext
    intro u
    rw [normalized_eval i.pos, Polynomial.eval_zero]
    by_contra ne
    have preserved := transfer_ice N u (oneFlip i) (t ∘ (finRotate N).symm) ne
    rw [spinCount_oneFlip] at preserved
    have rotated : spinCount (t ∘ (finRotate N).symm) = spinCount t :=
      Equiv.sum_comp (finRotate N).symm (fun j => (t j).val)
    obtain ⟨j, eq⟩ := oneFlip_of_count t (rotated.symm.trans preserved.symm)
    exact outside j eq
  simp [transferCoeff, poly]

private theorem oneFlip_injective (N : ℕ) : Function.Injective (@oneFlip N) := by
  intro i j eq
  by_contra ne
  simpa [oneFlip, ne] using congrFun eq i

/-- Restricting to the single-flip sector respects products when the left factor
preserves the sector. -/
theorem oneFlip_mul {N : ℕ} (A B : Op Spin (Fin N)) (h : preservesOneFlip A) :
    (A * B).submatrix oneFlip oneFlip =
      A.submatrix oneFlip oneFlip * B.submatrix oneFlip oneFlip := by
  ext i j
  simp only [Matrix.submatrix_apply, Matrix.mul_apply]
  let S := Finset.univ.image (@oneFlip N)
  rw [← Finset.sum_subset (Finset.subset_univ S)]
  · exact Finset.sum_image (fun x _ y _ eq => oneFlip_injective N eq)
  · intro s _ out
    have outside (k : Fin N) : s ≠ oneFlip k := by
      intro eq
      exact out (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, eq.symm⟩)
    rw [h i s outside, zero_mul]

/-- Clockwise distance from the row's flipped spin to the column's flipped spin. -/
def hopDistance {N : ℕ} (i j : Fin N) : ℕ :=
  if i.val ≤ j.val then j.val - i.val else N + j.val - i.val

/-- All entries of the normalized one-magnon polynomial, including the closing bond.
The single backward step uses the diagonal entry of the unnormalized transfer. -/
theorem oneFlip_polynomial {N : ℕ} (i j : Fin N) :
    normalizedPolynomial N (oneFlip i) (oneFlip j) =
      if finRotate N j = i then
        Polynomial.X * (Polynomial.X + 1) ^ (N - 1) + (Polynomial.X + 1) * Polynomial.X ^ (N - 1)
      else
        Polynomial.X ^ (hopDistance i j) * (Polynomial.X + 1) ^ (N - 2 - hopDistance i j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  apply Polynomial.funext
  intro u
  rw [normalized_oneFlip_eval]
  by_cases near : finRotate (n + 1) j = i
  · rw [ite_eq_left near, near, oneFlip_diagonal]
    simp
  rw [ite_eq_right near]
  have il := i.isLt
  have jl := j.isLt
  by_cases last : j = Fin.last n
  · subst j
    rw [finRotate_last] at near ⊢
    have pos : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr (Ne.symm near)
    rw [(oneFlip_hopping u _ _ pos).2]
    have dist : hopDistance i (Fin.last n) = n - i.val := by simp [hopDistance, Nat.le_of_lt_succ il]
    have e : n - 1 - (n - i.val) = i.val - 1 := by
      have : 0 < i.val := pos
      omega
    simp [dist, e, mul_comm]
  · have step := Fin.val_lt_last last
    let j' : Fin (n + 1) := ⟨j.val + 1, by omega⟩
    have r : finRotate (n + 1) j = j' := finRotate_of_lt step
    rw [r] at near ⊢
    rcases lt_or_gt_of_ne near with earlier | later
    · have lt : j.val + 1 < i.val := earlier
      have d : hopDistance i j = n + 1 + j.val - i.val := by
        simp [hopDistance, show ¬i.val ≤ j.val by omega]
      rw [(oneFlip_hopping u j' i earlier).2]
      have x : i.val - j'.val - 1 = n + 1 - 2 - hopDistance i j := by rw [d]; dsimp [j']; omega
      have y : j'.val + (n + 1 - 1 - i.val) = hopDistance i j := by rw [d]; dsimp [j']; omega
      rw [x, y]
      simp [mul_comm]
    · have lt : i.val < j.val + 1 := later
      have d : hopDistance i j = j.val - i.val := by simp [hopDistance, show i.val ≤ j.val by omega]
      rw [(oneFlip_hopping u i j' later).1]
      have x : j'.val - i.val - 1 = hopDistance i j := by rw [d]; dsimp [j']; omega
      have y : i.val + (n + 1 - 1 - j'.val) = n + 1 - 2 - hopDistance i j := by rw [d]; dsimp [j']; omega
      rw [x, y]
      simp

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
