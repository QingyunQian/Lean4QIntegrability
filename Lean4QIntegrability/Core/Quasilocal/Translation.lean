module

public import Lean4QIntegrability.Core.Quasilocal.Charges
import Mathlib.Order.Filter.Finite

/-! # Translation invariance of quasilocal charges

The fixed-point condition in quasilocality is exactly commutation with the
physical one-site translation. The density and decay estimates remain separate.
-/

@[expose] public section

open Filter

namespace Lean4QIntegrability

theorem Physical.commute_centered_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    (X A : Matrix ι ι ℂ) : Commute X (Physical.centered A) ↔ Commute X A := by
  simp only [commute_iff_eq, Physical.centered, Matrix.mul_sub, Matrix.sub_mul,
    mul_smul_comm, smul_mul_assoc, Matrix.mul_one, Matrix.one_mul, sub_left_inj]

namespace PhysicalChainFamily

variable (H : PhysicalChainFamily .periodic) (L : ℕ) (hL : L ∈ H.sizes)

/-- One more conjugation cycles the terms of the average. -/
theorem translation_commute_average (invariant : H.ShiftInvariant L hL) (A : H.Phys L hL) :
    Commute (H.translation L hL) (H.translationAverage L hL A) := by
  let U := H.translation L hL
  let f (j : ℕ) := U ^ j * A * (U ^ j).conjTranspose
  have step (j : ℕ) : U * f j * U.conjTranspose = f (j + 1) := by
    simp only [f, pow_succ', Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have wrap : f L = f 0 := by
    simp only [f, U, H.translation_pow L hL invariant, pow_zero]
  have cycle := (Finset.sum_range_succ' f L).symm.trans (Finset.sum_range_succ f L)
  rw [wrap] at cycle
  have fixed : U * H.translationAverage L hL A * U.conjTranspose =
      H.translationAverage L hL A := by
    rw [translationAverage, mul_smul_comm, smul_mul_assoc, Finset.mul_sum, Finset.sum_mul]
    change (L : ℂ)⁻¹ • (∑ j ∈ Finset.range L, U * f j * U.conjTranspose) =
      (L : ℂ)⁻¹ • ∑ j ∈ Finset.range L, f j
    simp_rw [step, add_right_cancel cycle]
  have unitary : U.conjTranspose * U = 1 := (H.translation_unitary L hL invariant).1
  have eq := congrArg (fun Y => Y * U) fixed
  rw [Matrix.mul_assoc, unitary, Matrix.mul_one] at eq
  exact eq

/-- The average fixes exactly the operators commuting with one-site translation. -/
theorem translationAverage_eq_self_iff (invariant : H.ShiftInvariant L hL) (A : H.Phys L hL) :
    H.translationAverage L hL A = A ↔ Commute (H.translation L hL) A := by
  constructor
  · intro fixed
    exact fixed ▸ H.translation_commute_average L hL invariant A
  · intro h
    let U := H.translation L hL
    obtain ⟨left, right⟩ := H.translation_unitary L hL invariant
    have comm : Commute U U.conjTranspose := right.trans left.symm
    have fixed (j : ℕ) : U ^ j * A * (U ^ j).conjTranspose = A := by
      rw [(h.pow_left j).eq, Matrix.mul_assoc, Matrix.conjTranspose_pow, ← comm.mul_pow,
        right, one_pow, Matrix.mul_one]
    have pos : (L : ℂ) ≠ 0 := by exact_mod_cast (H.positive L hL).ne'
    change (L : ℂ)⁻¹ • (∑ j ∈ Finset.range L, U ^ j * A * (U ^ j).conjTranspose) = A
    simp_rw [fixed]
    rw [Finset.sum_const, Finset.card_range, ← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
      inv_mul_cancel₀ pos, one_smul]

theorem translationAverage_idempotent (invariant : H.ShiftInvariant L hL) (A : H.Phys L hL) :
    H.translationAverage L hL (H.translationAverage L hL A) = H.translationAverage L hL A :=
  (H.translationAverage_eq_self_iff L hL invariant _).mpr
    (H.translation_commute_average L hL invariant A)

theorem commute_centeredPerSite_iff (X : H.Phys L hL) (A : H.OperatorFamily) :
    Commute X (H.centeredPerSite A L hL) ↔ Commute X (A L hL) := by
  have pos : (L : ℂ) ≠ 0 := by exact_mod_cast (H.positive L hL).ne'
  rw [centeredPerSite, commute_iff_eq, mul_smul_comm, smul_mul_assoc,
    smul_right_inj (inv_ne_zero pos), ← commute_iff_eq, Physical.commute_centered_iff]

theorem translationAverage_centeredPerSite_eq_self_iff (invariant : H.ShiftInvariant L hL)
    (A : H.OperatorFamily) :
    H.translationAverage L hL (H.centeredPerSite A L hL) = H.centeredPerSite A L hL ↔
      Commute (H.translation L hL) (A L hL) :=
  (H.translationAverage_eq_self_iff L hL invariant _).trans
    (H.commute_centeredPerSite_iff L hL _ A)

variable {H} {A : H.OperatorFamily} {n : ℕ}

/-- Quasilocality forces translation symmetry on all sufficiently large allowed rings. -/
theorem QL.eventually_commute_translation (h : H.QL A)
    (invariant : ∀ L hL, H.ShiftInvariant L hL) :
    ∀ᶠ L in H.lengthFilter, Commute (H.translation L.val L.property) (A L.val L.property) := by
  obtain ⟨B, _, _, _, _, _, _, _, fixed, _⟩ := h
  rw [H.eventually_length_iff]
  exact ⟨B, fun L hL large =>
    (H.translationAverage_centeredPerSite_eq_self_iff L hL (invariant L hL) A).mp
      (fixed L hL large)⟩

/-- In particular, already one group forces eventual translation symmetry of the energy. -/
theorem Charges.eventually_commute_translation (h : H.Charges n)
    (invariant : ∀ L hL, H.ShiftInvariant L hL) :
    ∀ᶠ L in H.lengthFilter,
      Commute (H.translation L.val L.property) (H.hamiltonian L.val L.property) :=
  h.energy.1.eventually_commute_translation invariant

/-- A single threshold for one fixed group suffices both for pairwise commutation
and for commutation with the translation. The threshold can depend on the group. -/
theorem Charges.exists_commuting_group (h : H.Charges n)
    (invariant : ∀ L hL, H.ShiftInvariant L hL) :
    ∃ Q : Fin (n + 1) → H.OperatorFamily, ∃ B : ℕ,
      (∀ a L hL, (Q a L hL).IsHermitian) ∧ Q 0 = H.hamiltonian ∧
      (∀ a, H.QL (Q a)) ∧ H.Independent Q ∧
      ∀ L (hL : L ∈ H.sizes), B ≤ L →
        (∀ a b, Commute (Q a L hL) (Q b L hL)) ∧
        ∀ a, Commute (H.translation L hL) (Q a L hL) := by
  obtain ⟨Q, B, herm, first, localities, pairwise, independent⟩ := h
  have shifted : ∀ᶠ L in H.lengthFilter, ∀ a,
      Commute (H.translation L.val L.property) (Q a L.val L.property) :=
    eventually_all.mpr fun a => (localities a).eventually_commute_translation invariant
  obtain ⟨C, common⟩ := (H.eventually_length_iff _).mp shifted
  exact ⟨Q, max B C, herm, first, localities, independent, fun L hL large =>
    ⟨pairwise L hL (le_of_max_le_left large), common L hL (le_of_max_le_right large)⟩⟩

end PhysicalChainFamily
end Lean4QIntegrability
