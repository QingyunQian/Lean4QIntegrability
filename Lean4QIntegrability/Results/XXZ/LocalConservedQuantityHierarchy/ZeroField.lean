module

public import Lean4QIntegrability.Tasks.XXZ.LocalConservedQuantityHierarchy
import Lean4QIntegrability.Models.XXZ.ParameterMap
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.Classification.Periodic
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField
import Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField.Density
import Mathlib.Tactic.FinCases

/-! The zero-field XXZ ring agrees with a classified spin-half chain from size two.
The one-site ring affects neither eventual bounds nor the active charges. -/

namespace Lean4QIntegrability.Results.XXZ.LocalConservedQuantityHierarchy

open Lean4QIntegrability.XXZ
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open Lean4QIntegrability.SpinHalfNearestNeighbor (bondDensity axis)
open NoHigherLocalCharges.ZeroField

private theorem bond_eq (p : Parameters) :
    bondDensity (toSpinHalfNearestNeighbor p) = density p.Δ := by
  have pair (a : Pauli) : PauliString.toOp ![a, a] = bondPair a := by
    change PauliString.toOp ![a, a] = PauliString.toOp (fun _ : Fin 2 => a)
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [bondDensity, toSpinHalfNearestNeighbor, axis, Fin.sum_univ_three,
    Matrix.diagonal_apply, Fin.reduceEq, ↓reduceIte, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail,
    Complex.ofReal_one, one_smul, Complex.ofReal_zero, zero_smul, add_zero, zero_add,
    pair, density]
  rfl

private noncomputable abbrev spin (p : Parameters) :=
  SpinHalfNearestNeighbor.periodic.family (toSpinHalfNearestNeighbor p)

private theorem agree {p : Parameters} (hp : zeroField p) {N : ℕ} (h : 2 ≤ N) :
    XXZ.hamiltonian .periodic p N =
      SpinHalfNearestNeighbor.hamiltonian .periodic (toSpinHalfNearestNeighbor p) N := by
  rw [hamiltonian_eq_translationSum hp h, SpinHalfNearestNeighbor.hamiltonian,
    dite_eq_left h, bond_eq]
  simp [toSpinHalfNearestNeighbor]

private theorem bounds {p : Parameters} (hp : zeroField p) (r : ℕ) :
    EventualRangeBound (XXZ.periodic.family p) r ↔ EventualRangeBound (spin p) r := by
  constructor
  · rintro ⟨M, bound⟩
    refine ⟨M, fun N hN le => ?_⟩
    change SpinHalfNearestNeighbor.hamiltonian .periodic _ N ∈ Chain.rangeLE (Fin 2) .periodic N r
    rw [← agree hp hN]
    exact bound N ((one_le_two : (1 : ℕ) ≤ 2).trans (show 2 ≤ N from hN)) le
  · rintro ⟨M, bound⟩
    refine ⟨max M 2, fun N _ le => ?_⟩
    change XXZ.hamiltonian .periodic p N ∈ Chain.rangeLE (Fin 2) .periodic N r
    rw [agree hp (le_of_max_le_right le)]
    exact bound N (le_of_max_le_right le) (le_of_max_le_left le)

/-- The verified range-three witness rules out the negative side of the spin-half
classification. Only the common sizes are needed to transport an eventual bound. -/
private theorem spin_hierarchy {p : Parameters} (hp : zeroField p) :
    Satisfies (spin p) := by
  by_contra neg
  obtain ⟨r, least, eliminate⟩ :=
    (SpinHalfNearestNeighbor.Classification.noHigherLocalCharges_iff_not_hierarchy
      (toSpinHalfNearestNeighbor p)).mpr neg
  apply NoHigherLocalCharges.periodicZeroField.satisfies p hp
  refine ⟨r, ⟨(bounds hp r).mpr least.1, fun s hs => least.2 ((bounds hp s).mp hs)⟩, ?_⟩
  intro k hk
  obtain ⟨B, out⟩ := eliminate k hk
  refine ⟨max B 2, fun N _ le Q hQ => ?_⟩
  change Chain.IsLocalCharge .periodic k (XXZ.hamiltonian .periodic p N) Q at hQ
  rw [agree hp (le_of_max_le_right le)] at hQ
  exact out N (le_of_max_le_right le) (le_of_max_le_left le) Q hQ

/-- At every real anisotropy the zero-field periodic XXZ chain admits an unbounded
hierarchy of mutually commuting Hermitian local conserved quantities. -/
public theorem periodicZeroField :
    Tasks.XXZ.LocalConservedQuantityHierarchy.periodic.zeroField where
  nonempty := NoHigherLocalCharges.periodicZeroField.nonempty
  applicable := NoHigherLocalCharges.periodicZeroField.applicable
  satisfies p hp := by
    obtain ⟨r, least, k, B, first, step, family⟩ := spin_hierarchy hp
    refine ⟨r, ⟨(bounds hp r).mpr least.1, fun s hs h => least.2 s hs ((bounds hp s).mp h)⟩,
      k, B, first, step, fun N _ => ?_⟩
    by_cases h : 2 ≤ N
    · obtain ⟨Q, valid, commute⟩ := family N h
      refine ⟨Q, fun a => ⟨(valid a).1, ?_, (valid a).2.2⟩, commute⟩
      change Chain.IsLocalCharge .periodic _ (XXZ.hamiltonian .periodic p N) (Q a)
      rw [agree hp h]
      exact (valid a).2.1
    · have empty (a : Available B N) : False := by
        have mono (i : ℕ) (hi : 1 ≤ i) : k 1 ≤ k i := by
          induction i, hi using Nat.le_induction with
          | base => exact le_rfl
          | succ i hi ih => exact ih.trans (step i hi).1.le
        have pos := first.trans_le (mono a.val a.property.1)
        have size := (step a.val a.property.1).2.trans a.property.2
        omega
      exact ⟨fun a => (empty a).elim, fun a => (empty a).elim, fun a => (empty a).elim⟩

end Lean4QIntegrability.Results.XXZ.LocalConservedQuantityHierarchy
