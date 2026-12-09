module

public import Lean4QIntegrability.Tasks.XXZ.ReshetikhinCondition
import Lean4QIntegrability.Knowledge.Pauli.Locality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Lean4QIntegrability.Results.XXZ.ReshetikhinCondition

open Lean4QIntegrability.ReshetikhinCondition

/-- The same Pauli matrix on both sites of a bond. -/
private abbrev bondPair (a : Pauli) : Op (Fin 2) (Fin 2) :=
  PauliString.toOp (fun _ : Fin 2 => a)

/-- The bond density `X ⊗ X + Y ⊗ Y + Δ Z ⊗ Z`. -/
private def zeroFieldDensity (Δ : ℝ) : Op (Fin 2) (Fin 2) :=
  bondPair .X + bondPair .Y + (Δ : ℂ) • bondPair .Z

/-- The witness `K = 4 [(1 + Δ²)(X ⊗ X + Y ⊗ Y) + 2 Δ Z ⊗ Z]`. -/
private def zeroFieldWitness (Δ : ℝ) : Op (Fin 2) (Fin 2) :=
  (4 * (1 + (Δ : ℂ) ^ 2)) • (bondPair .X + bondPair .Y) + (8 * (Δ : ℂ)) • bondPair .Z

private theorem zeroFieldDensity_isHermitian (Δ : ℝ) : (zeroFieldDensity Δ).IsHermitian := by
  have real {A : Op (Fin 2) (Fin 2)} (h : A.IsHermitian) : ((Δ : ℂ) • A).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, h.eq, Complex.star_def, Complex.conj_ofReal]
  exact ((PauliString.toOp_isHermitian _).add (PauliString.toOp_isHermitian _)).add
    (real (PauliString.toOp_isHermitian _))

-- Each directed bond, including those on the two-site ring, has distinct sites.
private theorem embed_bondPair {N : ℕ} (hN : 2 ≤ N) (j : Fin N) (a : Pauli) :
    Op.embed (Chain.shift j hN) (bondPair a) = Chain.productAt ![a.matrix, a.matrix] j := by
  let e := Chain.shift j hN
  let w : PauliWord N := fun i => if i = j ∨ i = Chain.offset j 1 then a else .I
  have onBond (i : Fin 2) : w (e i) = a := by
    fin_cases i <;> simp [e, w]
  have offBond (i : Fin N) (hi : i ∉ Set.range e) : w i = .I := by
    have h₀ : i ≠ j := fun h => hi ⟨0, by simpa [e] using h.symm⟩
    have h₁ : i ≠ Chain.offset j 1 := fun h => hi ⟨1, by simpa [e] using h.symm⟩
    simp [w, h₀, h₁]
  change Op.embed e (PauliWord.matrix (fun _ => a)) = _
  rw [PauliWord.embed_matrix e _ w onBond offBond]
  simp only [PauliWord.matrix, PauliString.toOp, Chain.productAt, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero, Fin.val_zero, Chain.offset_zero,
    Op.site, Op.tensor_mul]
  apply congrArg Op.tensor
  funext i
  have distinct : j ≠ Chain.offset j 1 := by
    simpa [e] using e.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  by_cases h₀ : i = j
  · subst i
    simp [w, distinct]
  · by_cases h₁ : i = Chain.offset j 1
    · subst i
      simp [w, distinct.symm]
    · simp [w, h₀, h₁, Pauli.matrix]

private theorem zeroFieldDensity_generates (p : XXZ.Parameters) (hp : XXZ.zeroField p) :
    IsBondDensity (XXZ.periodic.family p) (zeroFieldDensity p.Δ) := by
  have field : ∀ N (j : Fin N), p.h N j = 0 := hp
  refine ⟨zeroFieldDensity_isHermitian _, fun N _ h₂ => ?_⟩
  change Chain.translationSum .periodic h₂ (zeroFieldDensity p.Δ) = XXZ.hamiltonian .periodic p N
  simp only [Chain.translationSum, zeroFieldDensity, Op.embed_add, Op.embed_smul, embed_bondPair]
  simp [XXZ.hamiltonian, field, Chain.productSum, Finset.sum_add_distrib, Finset.smul_sum,
    Boundary.starts]

/-- A Pauli string on three sites. -/
private def word (a b c : Pauli) : Op (Fin 2) (Fin 3) :=
  PauliWord.matrix ![a, b, c]

private theorem word_mul (a b c a' b' c' : Pauli) :
    word a b c * word a' b' c' =
      (a.phase a' * b.phase b' * c.phase c') •
        word (a.combine a') (b.combine b') (c.combine c') := by
  have combined : PauliWord.combine ![a, b, c] ![a', b', c'] =
      ![a.combine a', b.combine b', c.combine c'] := by
    funext i
    fin_cases i <;> rfl
  have phases : PauliWord.phase ![a, b, c] ![a', b', c'] =
      a.phase a' * b.phase b' * c.phase c' := by
    simp [PauliWord.phase, Fin.prod_univ_three]
  rw [word, word, PauliWord.matrix_mul, combined, phases, word]

private theorem leftBond_bondPair (a : Pauli) : leftBond (bondPair a) = word a a .I := by
  refine PauliWord.embed_matrix _ (fun _ => a) ![a, a, .I] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi
    · rfl

private theorem rightBond_bondPair (a : Pauli) : rightBond (bondPair a) = word .I a a := by
  refine PauliWord.embed_matrix _ (fun _ => a) ![.I, a, a] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi

private theorem leftBond_add (A B : Op (Fin 2) (Fin 2)) :
    leftBond (A + B) = leftBond A + leftBond B :=
  Op.embed_add _ _ _

private theorem leftBond_smul (c : ℂ) (A : Op (Fin 2) (Fin 2)) :
    leftBond (c • A) = c • leftBond A :=
  Op.embed_smul _ _ _

private theorem rightBond_add (A B : Op (Fin 2) (Fin 2)) :
    rightBond (A + B) = rightBond A + rightBond B :=
  Op.embed_add _ _ _

private theorem rightBond_smul (c : ℂ) (A : Op (Fin 2) (Fin 2)) :
    rightBond (c • A) = c • rightBond A :=
  Op.embed_smul _ _ _

/-- The commutator of the two bond terms, as a combination of three-site Pauli strings. -/
private theorem bond_commutator (δ : ℂ) :
    ⁅word .X .X .I + word .Y .Y .I + δ • word .Z .Z .I,
        word .I .X .X + word .I .Y .Y + δ • word .I .Z .Z⁆ =
      (2 * Complex.I) • (word .X .Z .Y - word .Y .Z .X +
        δ • (word .Y .X .Z - word .X .Y .Z + word .Z .Y .X - word .Z .X .Y)) := by
  simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, word_mul,
    Pauli.phase, Pauli.combine]
  module

/-- `[h₁₂ + h₂₃, [h₁₂, h₂₃]] = K₂₃ - K₁₂` at every real `Δ`. -/
private theorem zeroField_localIdentity (Δ : ℝ) :
    LocalIdentity (zeroFieldDensity Δ) (zeroFieldWitness Δ) := by
  rw [LocalIdentity]
  simp only [zeroFieldDensity, zeroFieldWitness, leftBond_add, leftBond_smul, rightBond_add,
    rightBond_smul, leftBond_bondPair, rightBond_bondPair]
  rw [bond_commutator]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  -- Both sides are now combinations of Pauli strings. Compare the coefficient of each string.
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-- The zero-field periodic XXZ chain satisfies the Reshetikhin condition at every real
anisotropy. -/
public theorem periodicZeroField : Tasks.XXZ.ReshetikhinCondition.periodic.zeroField := by
  refine ⟨⟨⟨0, fun _ _ => 0⟩, fun _ _ => rfl⟩, ?_, ?_⟩
  · intro p hp
    refine ⟨le_rfl, fun m => ⟨max 1 m, ?_, le_max_right _ _⟩, _, zeroFieldDensity_generates p hp⟩
    exact le_max_left 1 m
  · exact fun p hp =>
      ⟨_, zeroFieldDensity_generates p hp, _, zeroField_localIdentity p.Δ⟩

end Lean4QIntegrability.Results.XXZ.ReshetikhinCondition
