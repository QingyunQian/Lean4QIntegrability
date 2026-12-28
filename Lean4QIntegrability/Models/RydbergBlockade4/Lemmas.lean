module

public import Lean4QIntegrability.Models.RydbergBlockade4.Conditions
public import Mathlib.LinearAlgebra.Matrix.IsDiag
import Mathlib.Tactic.FinCases

@[expose] public section

namespace Lean4QIntegrability.RydbergBlockade4

private theorem vacant_hermitian : vacant.IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext i
  fin_cases i <;> simp

private theorem occupied_hermitian : occupied.IsHermitian := by
  apply Matrix.isHermitian_diagonal_of_self_adjoint
  funext i
  fin_cases i <;> simp

private theorem word_adjoint (A B C D : Matrix (Fin 2) (Fin 2) ℂ) :
    (Op.tensor ![A, B, C, D]).conjTranspose =
      Op.tensor ![A.conjTranspose, B.conjTranspose, C.conjTranspose, D.conjTranspose] := by
  rw [Op.tensor_conjTranspose]
  congr 1
  funext i
  fin_cases i <;> rfl

/-- Hermiticity holds on the physical space for every choice of the real parameters. -/
theorem hamiltonian_isHermitian (p : Parameters) {L : ℕ} (hL : 6 ≤ L) :
    (hamiltonian p L hL).IsHermitian := by
  apply Blockade.compress_hermitian
  apply Chain.translationSum_isHermitian
  simp only [Matrix.IsHermitian, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
    word_adjoint, Matrix.conjTranspose_one, vacant_hermitian.eq, occupied_hermitian.eq,
    (Pauli.matrix_isHermitian _).eq, Complex.star_def, Complex.conj_ofReal,
    map_div₀, map_ofNat]

/-- The full translation sum of the four-site density is a representative. -/
theorem hamiltonian_mem_localSpace (p : Parameters) {L : ℕ} (hL : 6 ≤ L) :
    hamiltonian p L hL ∈ Blockade.localSpace .periodic L 4 :=
  ⟨_, Chain.translationSum_mem_rangeLE (show 4 ≤ L by omega) le_rfl _, rfl⟩

private theorem word_isDiag {A B C D : Matrix (Fin 2) (Fin 2) ℂ}
    (ha : A.IsDiag) (hb : B.IsDiag) (hc : C.IsDiag) (hd : D.IsDiag) :
    (Op.tensor ![A, B, C, D]).IsDiag := by
  intro x y h
  obtain ⟨i, hi⟩ := Function.ne_iff.mp h
  rw [Op.tensor_apply]
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  fin_cases i
  · exact ha hi
  · exact hb hi
  · exact hc hi
  · exact hd hi

private theorem translated_isDiag {L : ℕ} (h : 4 ≤ L) {A : Op (Fin 2) (Fin 4)}
    (hA : A.IsDiag) : (Chain.translationSum .periodic h A).IsDiag := by
  intro x y hxy
  rw [Chain.translationSum, Matrix.sum_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  rw [Op.embed_apply]
  split
  · rename_i hoff
    apply hA
    intro heq
    apply hxy
    funext i
    by_cases hi : ∃ a, Chain.shift j h a = i
    · obtain ⟨a, rfl⟩ := hi
      exact congrFun heq a
    · exact hoff i (not_exists.mp hi)
  · rfl

/-- Diagonal parameters give a diagonal matrix in the legal bit-string basis. -/
theorem hamiltonian_isDiag {p : Parameters} (hp : diagonal p) {L : ℕ} (hL : 6 ≤ L) :
    (hamiltonian p L hL).IsDiag := by
  obtain ⟨ha, hb, hk⟩ := hp
  simp only [hamiltonian, ha, hb, hk, Complex.ofReal_zero, zero_div, zero_smul,
    zero_add, add_zero]
  apply Matrix.IsDiag.submatrix _ Subtype.val_injective
  apply translated_isDiag
  repeat' first
    | apply Matrix.IsDiag.add
    | apply Matrix.IsDiag.smul
    | apply word_isDiag
    | exact Matrix.isDiag_one
    | exact Matrix.isDiag_diagonal _

end Lean4QIntegrability.RydbergBlockade4
