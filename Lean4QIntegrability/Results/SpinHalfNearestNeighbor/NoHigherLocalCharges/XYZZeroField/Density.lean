module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions
public import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! The exchange density of the zero-field spin-1/2 ring and the density of its charge of
range three, for an arbitrary symmetric exchange matrix. No principal axes are chosen.

Write `h(A) = ∑_{αβ} A_{αβ} σ^α ⊗ σ^β` for a complex `3 × 3` matrix `A`, so that the bond
density of the model is `h(J)`.

* For any two matrices, `[h(A)₁₂, h(B)₂₃] = 2i ∑_{aed} T_{aed} σ^a ⊗ σ^e ⊗ σ^d` with
  `T_{aed} = ∑_{bc} A_{ab} ε_{bce} B_{cd}`, the cross product of row `a` of `A` and column `d`
  of `B` (`bond_commutator`).
* For symmetric `A`, `[h₁₂ + h₂₃, [h₁₂, h₂₃]] = K₂₃ - K₁₂` with
  `K = h(4 (tr(A²) A - A³))` (`exchange_localIdentity`). In principal axes this is
  `K = 4 ∑_α J_α (tr(J²) - J_α²) σ^α ⊗ σ^α`.
* The charge density is `i [h₁₂, h₂₃] = -2 ∑_{aed} T_{aed} σ^a ⊗ σ^e ⊗ σ^d`
  (`chargeDensity_eq`). -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField

open Chain (offset shift)
open ReshetikhinCondition (leftBond rightBond LocalIdentity)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis bondDensity hamiltonian)
open Results.XXZ.NoHigherLocalCharges.ZeroField (word word_mul embed_shift_word leftBond_smul
  rightBond_smul)

/-! ### The three axes -/

theorem axis_zero : axis 0 = .X := rfl

theorem axis_one : axis 1 = .Y := rfl

theorem axis_two : axis 2 = .Z := rfl

theorem axis_ne_I (α : Fin 3) : axis α ≠ .I := by
  fin_cases α <;> decide

theorem axis_injective : Function.Injective axis := by
  intro α β
  fin_cases α <;> fin_cases β <;> decide

/-! ### The exchange density -/

/-- The two-site operator `∑_{αβ} A_{αβ} σ^α ⊗ σ^β`. -/
noncomputable def exchange (A : Matrix (Fin 3) (Fin 3) ℂ) : Op (Fin 2) (Fin 2) :=
  ∑ α, ∑ β, A α β • PauliWord.matrix ![axis α, axis β]

/-- The exchange matrix of the model with complex entries. -/
noncomputable def couplings (p : Parameters) : Matrix (Fin 3) (Fin 3) ℂ :=
  p.J.map Complex.ofReal

theorem bondDensity_eq (p : Parameters) : bondDensity p = exchange (couplings p) := rfl

/-- At zero field the Hamiltonian of a ring of at least two sites is the sum of the exchange
density over its bonds. -/
theorem hamiltonian_eq_translationSum {p : Parameters} (hb : p.b = 0) {N : ℕ} (h₂ : 2 ≤ N) :
    hamiltonian .periodic p N = Chain.translationSum .periodic h₂ (exchange (couplings p)) := by
  simp [hamiltonian, hb, h₂, bondDensity_eq]

/-! ### Sums of translates -/

theorem translationSum_smul {m N : ℕ} (h : m ≤ N) (c : ℂ) (A : Op (Fin 2) (Fin m)) :
    Chain.translationSum .periodic h (c • A) = c • Chain.translationSum .periodic h A := by
  simp only [Chain.translationSum, Op.embed_smul, Finset.smul_sum]

theorem translationSum_sum {ι : Type*} {m N : ℕ} (h : m ≤ N) (S : Finset ι)
    (f : ι → Op (Fin 2) (Fin m)) :
    Chain.translationSum .periodic h (∑ x ∈ S, f x) =
      ∑ x ∈ S, Chain.translationSum .periodic h (f x) := by
  simp only [Chain.translationSum, Op.embed_sum]
  exact Finset.sum_comm

/-- The translates of a Pauli string are the string placed at every site of the ring. -/
theorem translationSum_word {m N : ℕ} (h : m ≤ N) (w : PauliWord m) :
    Chain.translationSum .periodic h w.matrix = ∑ j : Fin N, (placed j w).matrix := by
  simp only [Chain.translationSum, Boundary.starts, embed_shift_word]

/-- The exchange part of the Hamiltonian, as Pauli strings on the ring. -/
theorem translationSum_exchange {N : ℕ} (h₂ : 2 ≤ N) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Chain.translationSum .periodic h₂ (exchange A) =
      ∑ α, ∑ β, A α β • ∑ j : Fin N, (placed j ![axis α, axis β]).matrix := by
  simp only [exchange, translationSum_sum, translationSum_smul, translationSum_word]

/-! ### The two bonds of three sites -/

theorem leftBond_pair (a b : Pauli) : leftBond (PauliWord.matrix ![a, b]) = word a b .I := by
  refine PauliWord.embed_matrix _ ![a, b] ![a, b, .I] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi
    · rfl

theorem rightBond_pair (a b : Pauli) : rightBond (PauliWord.matrix ![a, b]) = word .I a b := by
  refine PauliWord.embed_matrix _ ![a, b] ![.I, a, b] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i <;> rfl
  · fin_cases i
    · rfl
    · exact absurd ⟨0, rfl⟩ hi
    · exact absurd ⟨1, rfl⟩ hi

theorem leftBond_sum {ι : Type*} (S : Finset ι) (f : ι → Op (Fin 2) (Fin 2)) :
    leftBond (∑ x ∈ S, f x) = ∑ x ∈ S, leftBond (f x) :=
  Op.embed_sum _ _ _

theorem rightBond_sum {ι : Type*} (S : Finset ι) (f : ι → Op (Fin 2) (Fin 2)) :
    rightBond (∑ x ∈ S, f x) = ∑ x ∈ S, rightBond (f x) :=
  Op.embed_sum _ _ _

theorem leftBond_exchange (A : Matrix (Fin 3) (Fin 3) ℂ) :
    leftBond (exchange A) = ∑ α, ∑ β, A α β • word (axis α) (axis β) .I := by
  simp only [exchange, leftBond_sum, leftBond_smul, leftBond_pair]

theorem rightBond_exchange (A : Matrix (Fin 3) (Fin 3) ℂ) :
    rightBond (exchange A) = ∑ α, ∑ β, A α β • word .I (axis α) (axis β) := by
  simp only [exchange, rightBond_sum, rightBond_smul, rightBond_pair]

/-! ### The commutator of the two bond terms -/

/-- The cross product of two vectors with three components. -/
def cross (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- `T_{aed} = ∑_{bc} A_{ab} ε_{bce} B_{cd}`: component `e` of the cross product of row `a`
of `A` and column `d` of `B`. -/
def triple (A B : Matrix (Fin 3) (Fin 3) ℂ) (a e d : Fin 3) : ℂ :=
  cross (A a) (fun c => B c d) e

/-- `[h(A)₁₂, h(B)₂₃] = 2i ∑_{aed} T_{aed} σ^a ⊗ σ^e ⊗ σ^d`. -/
theorem bond_commutator (A B : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅leftBond (exchange A), rightBond (exchange B)⁆ =
      (2 * Complex.I) • ∑ a, ∑ e, ∑ d, triple A B a e d • word (axis a) (axis e) (axis d) := by
  rw [leftBond_exchange, rightBond_exchange]
  simp only [Fin.sum_univ_three, axis_zero, axis_one, axis_two, triple, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, word_mul,
    Pauli.phase, Pauli.combine]
  module

/-- For a symmetric exchange matrix `A`, `[h₁₂ + h₂₃, [h₁₂, h₂₃]] = K₂₃ - K₁₂` with
`K = h(4 (tr(A²) A - A³))`. -/
theorem exchange_localIdentity {A : Matrix (Fin 3) (Fin 3) ℂ} (symm : A.IsSymm) :
    LocalIdentity (exchange A) (exchange ((4 : ℂ) • ((A * A).trace • A - A * A * A))) := by
  have h₁₀ : A 1 0 = A 0 1 := symm.apply 0 1
  have h₂₀ : A 2 0 = A 0 2 := symm.apply 0 2
  have h₂₁ : A 2 1 = A 1 2 := symm.apply 1 2
  rw [LocalIdentity, bond_commutator, leftBond_exchange, rightBond_exchange, leftBond_exchange,
    rightBond_exchange]
  simp only [Fin.sum_univ_three, axis_zero, axis_one, axis_two, triple, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, Matrix.smul_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.trace,
    Matrix.diag_apply, h₁₀, h₂₀, h₂₁]
  simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, word_mul,
    Pauli.phase, Pauli.combine]
  -- Both sides are now combinations of Pauli strings. Compare the coefficient of each string.
  match_scalars <;> ring_nf <;> simp only [Complex.I_sq] <;> ring

/-! ### The charge density -/

/-- The density `i [h₁₂, h₂₃]` of the charge of range three. -/
noncomputable def chargeDensity (A : Matrix (Fin 3) (Fin 3) ℂ) : Op (Fin 2) (Fin 3) :=
  Complex.I • ⁅leftBond (exchange A), rightBond (exchange A)⁆

theorem chargeDensity_eq (A : Matrix (Fin 3) (Fin 3) ℂ) :
    chargeDensity A =
      (-2 : ℂ) • ∑ a, ∑ e, ∑ d, triple A A a e d • word (axis a) (axis e) (axis d) := by
  rw [chargeDensity, bond_commutator, smul_smul]
  congr 1
  linear_combination (2 : ℂ) * Complex.I_mul_I

theorem translationSum_chargeDensity {N : ℕ} (h₃ : 3 ≤ N) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Chain.translationSum .periodic h₃ (chargeDensity A) =
      Complex.I • Chain.translationSum .periodic h₃
        ⁅leftBond (exchange A), rightBond (exchange A)⁆ :=
  translationSum_smul h₃ _ _

/-- The charge on a ring, as Pauli strings on the ring. -/
theorem translationSum_chargeDensity_eq {N : ℕ} (h₃ : 3 ≤ N) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    Chain.translationSum .periodic h₃ (chargeDensity A) =
      (-2 : ℂ) • ∑ a, ∑ e, ∑ d, triple A A a e d •
        ∑ j : Fin N, (placed j ![axis a, axis e, axis d]).matrix := by
  simp only [chargeDensity_eq, word, translationSum_sum, translationSum_smul,
    translationSum_word]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField
