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

theorem site_mem_rangeLE (a : Pauli) {N} (j : Fin N) :
    Op.site a.matrix j ∈ Chain.rangeLE (Fin 2) .periodic N 2 := by
  rw [site_eq_word]
  apply PauliWord.mem_rangeLE
  refine Or.inr ⟨j, fun i hi => ⟨0, by decide, ?_⟩⟩
  rw [Chain.offset_zero]
  by_contra h
  simp [siteWord, h] at hi

private theorem one_productAt (a : Pauli) {N} (j : Fin N) :
    Chain.productAt ![a.matrix] j = Op.site a.matrix j := by
  simp [Chain.productAt]

theorem fieldSum_isHermitian (a : Pauli) (N : ℕ) :
    (Chain.productSum .periodic N ![a.matrix]).IsHermitian := by
  simp only [Matrix.IsHermitian, Chain.productSum, Matrix.conjTranspose_sum, one_productAt,
    (site_isHermitian a _).eq]

theorem fieldSum_mem_rangeLE (a : Pauli) (N : ℕ) :
    Chain.productSum .periodic N ![a.matrix] ∈ Chain.rangeLE (Fin 2) .periodic N 2 := by
  exact Submodule.sum_mem _ fun j _ => one_productAt a j ▸ site_mem_rangeLE a j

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

theorem bondSum_isHermitian (a : Pauli) (N : ℕ) :
    (Chain.productSum .periodic N ![a.matrix, a.matrix]).IsHermitian := by
  simp only [Matrix.IsHermitian, Chain.productSum, Matrix.conjTranspose_sum, bond_eq_word,
    (PauliString.toOp_isHermitian _).eq]

theorem bondSum_mem_rangeLE (a : Pauli) (N : ℕ) :
    Chain.productSum .periodic N ![a.matrix, a.matrix] ∈ Chain.rangeLE (Fin 2) .periodic N 2 := by
  apply Submodule.sum_mem
  intro j _
  rw [bond_eq_word]
  apply PauliWord.mem_rangeLE
  refine Or.inr ⟨j, fun i hi => ?_⟩
  by_cases h₀ : i = j
  · exact ⟨0, by decide, by simpa using h₀⟩
  by_cases h₁ : i = Chain.offset j 1
  · exact ⟨1, by decide, h₁⟩
  simp [bondWord, h₀, h₁] at hi

end Lean4QIntegrability.Pauli
