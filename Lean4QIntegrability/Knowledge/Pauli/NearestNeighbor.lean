module

public import Lean4QIntegrability.Knowledge.Pauli.Locality

@[expose] public section

namespace Lean4QIntegrability.Pauli

private def siteWord (a : Pauli) {N} (j : Fin N) : PauliWord N :=
  fun i => if i = j then a else .I

private theorem site_eq_word (a : Pauli) {N} (j : Fin N) :
    Op.site a.matrix j = (siteWord a j).matrix := by
  apply congrArg Op.tensor
  funext i
  by_cases h : i = j <;> simp [Function.update, siteWord, h, matrix]

theorem site_isHermitian (a : Pauli) {N} (j : Fin N) : (Op.site a.matrix j).IsHermitian := by
  rw [site_eq_word]
  exact PauliString.toOp_isHermitian _

/-- A string whose nonidentity factors lie in a block that the boundary allows has range at
most the length of that block. -/
private theorem word_mem_rangeLE {b : Boundary} {m N k : ℕ} (h : m ≤ N) (hk : m ≤ k)
    {j : Fin N} (hj : j ∈ b.starts N m) {w : PauliWord N}
    (support : ∀ i, w i ≠ .I → ∃ d < m, i = Chain.offset j d) :
    w.matrix ∈ Chain.rangeLE (Fin 2) b N k := by
  let e := Chain.shift j h
  have off (i : Fin N) (hi : i ∉ Set.range e) : w i = .I := by
    by_contra active
    obtain ⟨d, dm, rfl⟩ := support i active
    exact hi ⟨⟨d, dm⟩, rfl⟩
  rw [← PauliWord.embed_matrix e (w ∘ e) w (fun _ => rfl) off]
  exact Chain.embed_shift_mem_rangeLE h hk hj _

theorem site_mem_rangeLE (b : Boundary) (a : Pauli) {N} (j : Fin N) :
    Op.site a.matrix j ∈ Chain.rangeLE (Fin 2) b N 2 := by
  rw [site_eq_word]
  have hj : j ∈ b.starts N 1 := by cases b <;> simp [Boundary.starts]
  refine word_mem_rangeLE j.pos (by decide) hj fun i hi => ⟨0, by decide, ?_⟩
  rw [Chain.offset_zero]
  by_contra h
  simp [siteWord, h] at hi

private theorem one_productAt (a : Pauli) {N} (j : Fin N) :
    Chain.productAt ![a.matrix] j = Op.site a.matrix j := by
  simp [Chain.productAt]

theorem fieldSum_isHermitian (b : Boundary) (a : Pauli) (N : ℕ) :
    (Chain.productSum b N ![a.matrix]).IsHermitian := by
  simp only [Matrix.IsHermitian, Chain.productSum, Matrix.conjTranspose_sum, one_productAt,
    (site_isHermitian a _).eq]

theorem fieldSum_mem_rangeLE (b : Boundary) (a : Pauli) (N : ℕ) :
    Chain.productSum b N ![a.matrix] ∈ Chain.rangeLE (Fin 2) b N 2 := by
  exact Submodule.sum_mem _ fun j _ => one_productAt a j ▸ site_mem_rangeLE b a j

/-- Equal Pauli factors cancel when the two ends of a bond coincide on a one-site ring. -/
private def bondWord (a : Pauli) {N} (j : Fin N) : PauliWord N :=
  fun i => if decide (i = j) ^^ decide (i = Chain.offset j 1) then a else .I

private theorem bond_eq_word (a : Pauli) {N} (j : Fin N) :
    Chain.productAt ![a.matrix, a.matrix] j = (bondWord a j).matrix := by
  have square : a.matrix * a.matrix = 1 := by
    ext s t
    rw [Matrix.mul_apply, entry_mul]
    cases a <;> simp [phase, combine, matrix]
  simp only [Chain.productAt, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Fin.val_zero, Chain.offset_zero, Op.site, Op.tensor_mul]
  apply congrArg Op.tensor
  funext i
  change Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) j a.matrix i *
    Function.update (fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ)) (Chain.offset j 1) a.matrix i =
    (bondWord a j i).matrix
  unfold bondWord
  generalize Chain.offset j 1 = l
  by_cases h₀ : i = j <;> by_cases h₁ : i = l <;>
    subst_vars <;> simp_all [Function.update, show Pauli.I.matrix = 1 by rfl]

theorem bondSum_isHermitian (b : Boundary) (a : Pauli) (N : ℕ) :
    (Chain.productSum b N ![a.matrix, a.matrix]).IsHermitian := by
  simp only [Matrix.IsHermitian, Chain.productSum, Matrix.conjTranspose_sum, bond_eq_word,
    (PauliString.toOp_isHermitian _).eq]

theorem bondSum_mem_rangeLE (b : Boundary) (a : Pauli) (N : ℕ) :
    Chain.productSum b N ![a.matrix, a.matrix] ∈ Chain.rangeLE (Fin 2) b N 2 := by
  apply Submodule.sum_mem
  intro j hj
  rw [bond_eq_word]
  have support (i : Fin N) (hi : bondWord a j i ≠ .I) : ∃ d < 2, i = Chain.offset j d := by
    by_cases h₀ : i = j
    · exact ⟨0, by decide, by simpa using h₀⟩
    by_cases h₁ : i = Chain.offset j 1
    · exact ⟨1, by decide, h₁⟩
    simp [bondWord, h₀, h₁] at hi
  cases b with
  | periodic => exact PauliWord.mem_rangeLE (Or.inr ⟨j, support⟩)
  | openFree =>
    have fits : 2 ≤ N := by
      have := (Finset.mem_filter.mp hj).2
      omega
    exact word_mem_rangeLE fits le_rfl hj support

end Lean4QIntegrability.Pauli
