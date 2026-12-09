module

public import Lean4QIntegrability.Models.XXZ.Conditions
public import Lean4QIntegrability.Criteria.ReshetikhinCondition.Basic
public import Lean4QIntegrability.Knowledge.Pauli.Window
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The bond density of the zero-field XXZ ring and the density of its charge of range three.

The density `h = X ⊗ X + Y ⊗ Y + Δ Z ⊗ Z` generates the Hamiltonian on every ring of at least
two sites and satisfies `[h₁₂ + h₂₃, [h₁₂, h₂₃]] = K₂₃ - K₁₂` with
`K = 4 [(1 + Δ²)(X ⊗ X + Y ⊗ Y) + 2 Δ Z ⊗ Z]`. Both facts are proved as in the accepted
`Results/XXZ/ReshetikhinCondition/ZeroField.lean`, whose lemmas are private. The charge density
is

`i [h₁₂, h₂₃] = -2 (XZY - YZX) - 2 Δ (YXZ - XYZ + ZYX - ZXY)`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField

open Chain (offset shift)
open ReshetikhinCondition (leftBond rightBond LocalIdentity)

/-- The same Pauli matrix on both sites of a bond. -/
abbrev bondPair (a : Pauli) : Op (Fin 2) (Fin 2) :=
  PauliWord.matrix (fun _ : Fin 2 => a)

/-- The bond density `X ⊗ X + Y ⊗ Y + Δ Z ⊗ Z`. -/
noncomputable def density (Δ : ℝ) : Op (Fin 2) (Fin 2) :=
  bondPair .X + bondPair .Y + (Δ : ℂ) • bondPair .Z

/-- The operator `K = 4 [(1 + Δ²)(X ⊗ X + Y ⊗ Y) + 2 Δ Z ⊗ Z]` of the local identity. -/
noncomputable def witness (Δ : ℝ) : Op (Fin 2) (Fin 2) :=
  (4 * (1 + (Δ : ℂ) ^ 2)) • (bondPair .X + bondPair .Y) + (8 * (Δ : ℂ)) • bondPair .Z

/-- An embedded Pauli string is the string placed at the start of the block. -/
theorem embed_shift_word {m N : ℕ} (j : Fin N) (h : m ≤ N) (w : PauliWord m) :
    Op.embed (shift j h) w.matrix = (placed j w).matrix :=
  PauliWord.embed_matrix _ _ _ (fun a => placed_at j w h a)
    (fun i hi => placed_miss j w i fun d e => hi ⟨d, e.symm⟩)

/-! ### The Hamiltonian as a sum over bonds -/

-- Each directed bond, including those on the two-site ring, has distinct sites.
theorem embed_bondPair {N : ℕ} (hN : 2 ≤ N) (j : Fin N) (a : Pauli) :
    Op.embed (shift j hN) (bondPair a) = Chain.productAt ![a.matrix, a.matrix] j := by
  let e := shift j hN
  let w : PauliWord N := fun i => if i = j ∨ i = offset j 1 then a else .I
  have onBond (i : Fin 2) : w (e i) = a := by
    fin_cases i <;> simp [e, w]
  have offBond (i : Fin N) (hi : i ∉ Set.range e) : w i = .I := by
    have h₀ : i ≠ j := fun h => hi ⟨0, by simpa [e] using h.symm⟩
    have h₁ : i ≠ offset j 1 := fun h => hi ⟨1, by simpa [e] using h.symm⟩
    simp [w, h₀, h₁]
  change Op.embed e (PauliWord.matrix (fun _ => a)) = _
  rw [PauliWord.embed_matrix e _ w onBond offBond]
  simp only [PauliWord.matrix, PauliString.toOp, Chain.productAt, List.ofFn_succ, List.ofFn_zero,
    List.prod_cons, List.prod_nil, mul_one, Matrix.cons_val_zero, Fin.val_zero, Chain.offset_zero,
    Op.site, Op.tensor_mul]
  apply congrArg Op.tensor
  funext i
  have distinct : j ≠ offset j 1 := by
    simpa [e] using e.injective.ne (by decide : (0 : Fin 2) ≠ 1)
  by_cases h₀ : i = j
  · subst i
    simp [w, distinct]
  · by_cases h₁ : i = offset j 1
    · subst i
      simp [w, distinct.symm]
    · simp [w, h₀, h₁, Pauli.matrix]

/-- At zero field the Hamiltonian of a ring of at least two sites is the sum of the density
over its bonds. -/
theorem hamiltonian_eq_translationSum {p : XXZ.Parameters} (hp : XXZ.zeroField p) {N : ℕ}
    (h₂ : 2 ≤ N) :
    XXZ.hamiltonian .periodic p N = Chain.translationSum .periodic h₂ (density p.Δ) := by
  have field : ∀ N (j : Fin N), p.h N j = 0 := hp
  simp only [Chain.translationSum, density, Op.embed_add, Op.embed_smul, embed_bondPair]
  simp [XXZ.hamiltonian, field, Chain.productSum, Finset.sum_add_distrib, Finset.smul_sum,
    Boundary.starts]

/-- The density on the bond at `j`, as Pauli strings on the ring. -/
theorem embed_density {N : ℕ} (h₂ : 2 ≤ N) (j : Fin N) (Δ : ℝ) :
    Op.embed (shift j h₂) (density Δ) =
      (placed j (fun _ : Fin 2 => Pauli.X)).matrix + (placed j (fun _ : Fin 2 => Pauli.Y)).matrix
        + (Δ : ℂ) • (placed j (fun _ : Fin 2 => Pauli.Z)).matrix := by
  simp only [density, Op.embed_add, Op.embed_smul, bondPair, embed_shift_word]

/-! ### Pauli strings on three sites -/

/-- A Pauli string on three sites. -/
def word (a b c : Pauli) : Op (Fin 2) (Fin 3) :=
  PauliWord.matrix ![a, b, c]

theorem word_mul (a b c a' b' c' : Pauli) :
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

theorem leftBond_bondPair (a : Pauli) : leftBond (bondPair a) = word a a .I := by
  refine PauliWord.embed_matrix _ (fun _ => a) ![a, a, .I] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi
    · rfl

theorem rightBond_bondPair (a : Pauli) : rightBond (bondPair a) = word .I a a := by
  refine PauliWord.embed_matrix _ (fun _ => a) ![.I, a, a] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi

theorem leftBond_add (A B : Op (Fin 2) (Fin 2)) :
    leftBond (A + B) = leftBond A + leftBond B :=
  Op.embed_add _ _ _

theorem leftBond_smul (c : ℂ) (A : Op (Fin 2) (Fin 2)) :
    leftBond (c • A) = c • leftBond A :=
  Op.embed_smul _ _ _

theorem rightBond_add (A B : Op (Fin 2) (Fin 2)) :
    rightBond (A + B) = rightBond A + rightBond B :=
  Op.embed_add _ _ _

theorem rightBond_smul (c : ℂ) (A : Op (Fin 2) (Fin 2)) :
    rightBond (c • A) = c • rightBond A :=
  Op.embed_smul _ _ _

theorem leftBond_density (Δ : ℝ) :
    leftBond (density Δ) = word .X .X .I + word .Y .Y .I + (Δ : ℂ) • word .Z .Z .I := by
  simp only [density, leftBond_add, leftBond_smul, leftBond_bondPair]

theorem rightBond_density (Δ : ℝ) :
    rightBond (density Δ) = word .I .X .X + word .I .Y .Y + (Δ : ℂ) • word .I .Z .Z := by
  simp only [density, rightBond_add, rightBond_smul, rightBond_bondPair]

/-- The commutator of the two bond terms, as a combination of three-site Pauli strings. -/
theorem bond_commutator (δ : ℂ) :
    ⁅word .X .X .I + word .Y .Y .I + δ • word .Z .Z .I,
        word .I .X .X + word .I .Y .Y + δ • word .I .Z .Z⁆ =
      (2 * Complex.I) • (word .X .Z .Y - word .Y .Z .X +
        δ • (word .Y .X .Z - word .X .Y .Z + word .Z .Y .X - word .Z .X .Y)) := by
  simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, word_mul,
    Pauli.phase, Pauli.combine]
  module

/-- `[h₁₂ + h₂₃, [h₁₂, h₂₃]] = K₂₃ - K₁₂` at every real `Δ`. -/
theorem density_localIdentity (Δ : ℝ) : LocalIdentity (density Δ) (witness Δ) := by
  have left : leftBond (witness Δ) =
      (4 * (1 + (Δ : ℂ) ^ 2)) • (word .X .X .I + word .Y .Y .I) +
        (8 * (Δ : ℂ)) • word .Z .Z .I := by
    simp only [witness, leftBond_add, leftBond_smul, leftBond_bondPair]
  have right : rightBond (witness Δ) =
      (4 * (1 + (Δ : ℂ) ^ 2)) • (word .I .X .X + word .I .Y .Y) +
        (8 * (Δ : ℂ)) • word .I .Z .Z := by
    simp only [witness, rightBond_add, rightBond_smul, rightBond_bondPair]
  rw [LocalIdentity, leftBond_density, rightBond_density, left, right, bond_commutator]
  simp only [Ring.lie_def, mul_add, add_mul, mul_sub, sub_mul, smul_mul_assoc, mul_smul_comm,
    word_mul, Pauli.phase, Pauli.combine]
  -- Both sides are now combinations of Pauli strings. Compare the coefficient of each string.
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-! ### The charge density -/

/-- The density `i [h₁₂, h₂₃]` of the charge of range three. -/
noncomputable def chargeDensity (Δ : ℝ) : Op (Fin 2) (Fin 3) :=
  Complex.I • ⁅leftBond (density Δ), rightBond (density Δ)⁆

/-- The charge density contains `X Z Y` and `Y Z X` with coefficients `-2` and `2`, at every
`Δ`. -/
theorem chargeDensity_eq (Δ : ℝ) :
    chargeDensity Δ = (-2 : ℂ) • (word .X .Z .Y - word .Y .Z .X +
      (Δ : ℂ) • (word .Y .X .Z - word .X .Y .Z + word .Z .Y .X - word .Z .X .Y)) := by
  rw [chargeDensity, leftBond_density, rightBond_density, bond_commutator, smul_smul]
  congr 1
  linear_combination (2 : ℂ) * Complex.I_mul_I

theorem translationSum_chargeDensity {N : ℕ} (h₃ : 3 ≤ N) (Δ : ℝ) :
    Chain.translationSum .periodic h₃ (chargeDensity Δ) =
      Complex.I • Chain.translationSum .periodic h₃
        ⁅leftBond (density Δ), rightBond (density Δ)⁆ := by
  simp only [Chain.translationSum, chargeDensity, Op.embed_smul, Finset.smul_sum]

/-- The charge on a ring, as Pauli strings on the ring. -/
theorem translationSum_chargeDensity_eq {N : ℕ} (h₃ : 3 ≤ N) (Δ : ℝ) :
    Chain.translationSum .periodic h₃ (chargeDensity Δ) =
      (-2 : ℂ) • (∑ j : Fin N, (placed j ![Pauli.X, .Z, .Y]).matrix
        - ∑ j : Fin N, (placed j ![Pauli.Y, .Z, .X]).matrix
        + (Δ : ℂ) • (∑ j : Fin N, (placed j ![Pauli.Y, .X, .Z]).matrix
          - ∑ j : Fin N, (placed j ![Pauli.X, .Y, .Z]).matrix
          + ∑ j : Fin N, (placed j ![Pauli.Z, .Y, .X]).matrix
          - ∑ j : Fin N, (placed j ![Pauli.Z, .X, .Y]).matrix)) := by
  simp only [Chain.translationSum, Boundary.starts, chargeDensity_eq, word, Op.embed_smul,
    Op.embed_add, Op.embed_sub, embed_shift_word, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.smul_sum]

end Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
