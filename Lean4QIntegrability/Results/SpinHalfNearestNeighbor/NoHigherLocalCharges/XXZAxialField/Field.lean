module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Uniaxial
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.OnSite
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Density
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

/-! The field term of the spin-1/2 ring and its commutator with the exchange density, in the
given axes.

Write `f(β) = ∑_α β_α σ^α` for a field vector `β` and `h(A) = ∑_{αβ} A_{αβ} σ^α ⊗ σ^β` for an
exchange matrix `A`.

* On a ring of at least two sites the Hamiltonian is the sum of `h(J)` over the bonds plus the
  sum of `f(b)` over the sites (`hamiltonian_eq`), at every field.
* `[f ⊗ 1 + 1 ⊗ f, h(A)] = 2i ∑_{dg} τ_{dg} σ^d ⊗ σ^g` with
  `τ_{dg} = (β × A_{·g})_d + (β × A_{d·})_g`, the cross products of the field with column `g`
  and with row `d` of `A` (`zeeman_commutator`). In matrix form `τ = [β]_× A - A [β]_×`, where
  `[β]_× v = β × v`.
* For a symmetric exchange matrix of rank three with two distinct eigenvalues and a field on
  the axis of the simple eigenvalue, `τ = 0` (`torque_eq_zero`): then `J = a + (c - a) u uᵀ`
  with a unit vector `u` and `b = t u`, and both `u × u` and its transpose vanish. No axis is
  rotated. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField

open Chain (offset shift)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis bondDensity hamiltonian
  xxzAxialField uniaxial_iff fieldOnSimpleAxis_iff_multiple axialMatrix)
open XYZZeroField (exchange couplings bondDensity_eq cross axis_zero axis_one axis_two
  translationSum_smul translationSum_sum translationSum_word)

/-! ### The field term -/

/-- The one-site operator `∑_α β_α σ^α`. -/
noncomputable def zeeman (β : Fin 3 → ℂ) : Op (Fin 2) (Fin 1) :=
  ∑ α, β α • PauliWord.matrix ![axis α]

/-- The field of the model with complex components. -/
noncomputable def fieldVector (p : Parameters) : Fin 3 → ℂ :=
  fun α => (p.b α : ℂ)

/-- A Pauli matrix at one site of the ring is a string of length one placed there. -/
theorem site_eq_placed (a : Pauli) {N : ℕ} (j : Fin N) :
    Op.site a.matrix j = (placed j ![a]).matrix := by
  apply congrArg Op.tensor
  funext i
  by_cases h : i = j
  · subst h
    have at_start := placed_at i ![a] i.pos 0
    simp only [Fin.val_zero, Chain.offset_zero] at at_start
    simp [at_start]
  · have miss : placed j ![a] i = .I :=
      placed_miss j _ i fun d e => h (by simpa using e)
    simp [Function.update, h, miss, Pauli.matrix]

/-- The Hamiltonian of a ring of at least two sites: the exchange density on every bond and
the field term at every site. -/
theorem hamiltonian_eq (p : Parameters) {N : ℕ} (h₂ : 2 ≤ N) :
    hamiltonian .periodic p N =
      Chain.translationSum .periodic h₂ (exchange (couplings p)) +
        Chain.translationSum .periodic (show 1 ≤ N by omega) (zeeman (fieldVector p)) := by
  simp only [hamiltonian, h₂, dite_true, bondDensity_eq, zeeman, fieldVector, translationSum_sum,
    translationSum_smul, translationSum_word, site_eq_placed]

/-! ### Pauli strings on two sites -/

/-- A Pauli string on two sites. -/
def pair (a b : Pauli) : Op (Fin 2) (Fin 2) :=
  PauliWord.matrix ![a, b]

theorem pair_mul (a b a' b' : Pauli) :
    pair a b * pair a' b' = (a.phase a' * b.phase b') • pair (a.combine a') (b.combine b') := by
  have combined : PauliWord.combine ![a, b] ![a', b'] = ![a.combine a', b.combine b'] := by
    funext i
    fin_cases i <;> rfl
  have phases : PauliWord.phase ![a, b] ![a', b'] = a.phase a' * b.phase b' := by
    simp [PauliWord.phase, Fin.prod_univ_two]
  rw [pair, pair, PauliWord.matrix_mul, combined, phases, pair]

theorem firstSite_letter (a : Pauli) : firstSite (PauliWord.matrix ![a]) = pair a .I := by
  refine PauliWord.embed_matrix _ ![a] ![a, .I] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i
    rfl
  · fin_cases i
    · exact absurd ⟨0, rfl⟩ hi
    · rfl

theorem secondSite_letter (a : Pauli) : secondSite (PauliWord.matrix ![a]) = pair .I a := by
  refine PauliWord.embed_matrix _ ![a] ![.I, a] (fun i => ?_) (fun i hi => ?_)
  · fin_cases i
    rfl
  · fin_cases i
    · rfl
    · exact absurd ⟨0, rfl⟩ hi

theorem firstSite_zeeman (β : Fin 3 → ℂ) :
    firstSite (zeeman β) = ∑ α, β α • pair (axis α) .I := by
  simp only [zeeman, firstSite, Op.embed_sum, Op.embed_smul]
  exact Finset.sum_congr rfl fun α _ => congrArg _ (firstSite_letter (axis α))

theorem secondSite_zeeman (β : Fin 3 → ℂ) :
    secondSite (zeeman β) = ∑ α, β α • pair .I (axis α) := by
  simp only [zeeman, secondSite, Op.embed_sum, Op.embed_smul]
  exact Finset.sum_congr rfl fun α _ => congrArg _ (secondSite_letter (axis α))

theorem exchange_eq_pairs (A : Matrix (Fin 3) (Fin 3) ℂ) :
    exchange A = ∑ α, ∑ β, A α β • pair (axis α) (axis β) := rfl

/-! ### The commutator of the field term with the exchange density -/

/-- `τ_{dg} = (β × A_{·g})_d + (β × A_{d·})_g`: the cross products of the field with column
`g` and with row `d` of the exchange matrix. -/
def torque (β : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) (d g : Fin 3) : ℂ :=
  cross β (fun k => A k g) d + cross β (A d) g

/-- `[f ⊗ 1 + 1 ⊗ f, h(A)] = 2i ∑_{dg} τ_{dg} σ^d ⊗ σ^g`. -/
theorem zeeman_commutator (β : Fin 3 → ℂ) (A : Matrix (Fin 3) (Fin 3) ℂ) :
    ⁅firstSite (zeeman β) + secondSite (zeeman β), exchange A⁆ =
      (2 * Complex.I) • ∑ d, ∑ g, torque β A d g • pair (axis d) (axis g) := by
  rw [firstSite_zeeman, secondSite_zeeman, exchange_eq_pairs]
  simp only [Fin.sum_univ_three, axis_zero, axis_one, axis_two, torque, cross,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, pair_mul,
    Pauli.phase, Pauli.combine]
  module

/-- The field term on the two sites of a bond commutes with the exchange density as soon as
`τ = 0`. -/
theorem commute_zeeman_exchange {β : Fin 3 → ℂ} {A : Matrix (Fin 3) (Fin 3) ℂ}
    (zero : ∀ d g, torque β A d g = 0) :
    Commute (firstSite (zeeman β) + secondSite (zeeman β)) (exchange A) := by
  rw [commute_iff_lie_eq, zeeman_commutator]
  simp [zero]

/-! ### The field on the simple axis -/

/-- A symmetric exchange matrix of rank three with two distinct eigenvalues and a field on the
axis of the simple eigenvalue have `τ = 0`. -/
theorem torque_eq_zero {p : Parameters} (hp : xxzAxialField p) (d g : Fin 3) :
    torque (fieldVector p) (couplings p) d g = 0 := by
  obtain ⟨symm, rank, count, onAxis⟩ := hp
  obtain ⟨a, c, u, -, -, ne, unit, h⟩ := (uniaxial_iff p).mp ⟨symm, rank, count⟩
  obtain ⟨t, ht⟩ := (fieldOnSimpleAxis_iff_multiple p unit ne h).mp onAxis
  simp only [torque, cross, fieldVector, couplings, Matrix.map_apply, h, ht]
  fin_cases d <;> fin_cases g <;> simp [axialMatrix, Matrix.vecMulVec] <;> ring

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField
