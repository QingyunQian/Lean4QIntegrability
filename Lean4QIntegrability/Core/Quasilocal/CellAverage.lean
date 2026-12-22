module

public import Lean4QIntegrability.Core.Quasilocal.Translation
public import Lean4QIntegrability.Core.Physical.HilbertSchmidt

/-! # Translation averages for a two-site cell

A covariant decomposition of a translation-invariant sum need only respect
translations by two sites. Averaging the two adjacent contributions yields
the exact per-site density. -/

@[expose] public section

namespace Lean4QIntegrability.PhysicalChainFamily
noncomputable section

open Matrix

variable {H : PhysicalChainFamily .periodic} {L : ℕ} {hL : L ∈ H.sizes}

private theorem average_shift (invariant : H.ShiftInvariant L hL) (A : H.Phys L hL) :
    let U := H.translation L hL
    H.translationAverage L hL (U * A * Uᴴ) = H.translationAverage L hL A := by
  intro U
  have same : U * H.translationAverage L hL A * Uᴴ = H.translationAverage L hL A := by
    rw [(H.translation_commute_average L hL invariant A).eq, Matrix.mul_assoc,
      (H.translation_unitary L hL invariant).2, Matrix.mul_one]
  refine Eq.trans ?_ same
  unfold translationAverage
  rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  change U ^ j * (U * A * Uᴴ) * (U ^ j)ᴴ = U * (U ^ j * A * (U ^ j)ᴴ) * Uᴴ
  rw [Matrix.conjTranspose_pow]
  simp only [Matrix.mul_assoc, ← Matrix.mul_assoc (U ^ j) U, ← Matrix.mul_assoc U (U ^ j),
    ← pow_succ, ← pow_succ']

private theorem average_shift_two (invariant : H.ShiftInvariant L hL) {A B : H.Phys L hL}
    (eq : H.translation L hL ^ 2 * A = B * H.translation L hL ^ 2) :
    H.translationAverage L hL B = H.translationAverage L hL A := by
  let U := H.translation L hL
  have hu : U * Uᴴ = 1 := (H.translation_unitary L hL invariant).2
  have two : U * (U * A * Uᴴ) * Uᴴ = B := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_two, eq, pow_two]
    change B * (U * U) * Uᴴ * Uᴴ = B
    rw [← Matrix.mul_assoc B, Matrix.mul_assoc _ U Uᴴ, hu, Matrix.mul_one,
      Matrix.mul_assoc, hu, Matrix.mul_one]
  rw [← two, average_shift invariant, average_shift invariant]

private theorem average_sum (F : Fin L → H.Phys L hL) :
    ∑ j, H.translationAverage L hL (F j) = H.translationAverage L hL (∑ j, F j) := by
  simp only [translationAverage, Finset.mul_sum, Finset.sum_mul, ← Finset.smul_sum]
  rw [Finset.sum_comm]

private theorem pair_sum [NeZero L] {F : Fin L → H.Phys L hL}
    (period : ∀ j, F (j + 2) = F j) :
    (L : ℂ) • (F 0 + F 1) = (2 : ℂ) • ∑ j, F j := by
  have one : (1 : Fin L) + 1 = 2 := by
    apply Fin.ext
    change (1 % L + 1 % L) % L = 2 % L
    simp
  let idx (a : ℕ) : Fin L := ⟨a % L, Nat.mod_lt _ (NeZero.pos L)⟩
  have step (a : ℕ) : F (idx a) + F (idx a + 1) = F 0 + F 1 := by
    induction a with
    | zero =>
      have z : idx 0 = 0 := by apply Fin.ext; simp [idx]
      rw [z, zero_add]
    | succ a ih =>
      have s : idx (a + 1) = idx a + 1 := by
        apply Fin.ext
        change (a + 1) % L = (a % L + 1 % L) % L
        simp
      rw [s, add_assoc, one, period, add_comm, ih]
  have fixed (j : Fin L) : F j + F (j + 1) = F 0 + F 1 := by
    have eqj : idx j.val = j := Fin.ext (Nat.mod_eq_of_lt j.isLt)
    simpa only [eqj] using step j.val
  have cycle : ∑ j : Fin L, F (j + 1) = ∑ j, F j := Equiv.sum_comp (Equiv.addRight 1) F
  calc
    _ = ∑ _j : Fin L, (F 0 + F 1) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
    _ = ∑ j : Fin L, (F j + F (j + 1)) := (Finset.sum_congr rfl (fun j _ => fixed j)).symm
    _ = _ := by rw [Finset.sum_add_distrib, cycle, two_smul]

/-- The two-site average of any covariant decomposition of a translation-invariant
sum gives its exact per-site density. The two terms need not be translates by one site. -/
theorem translationAverage_cell [NeZero L] (invariant : H.ShiftInvariant L hL)
    (F : Fin L → H.Phys L hL)
    (cov : ∀ j, H.translation L hL ^ 2 * F j = F (j + 2) * H.translation L hL ^ 2)
    (fixed : Commute (H.translation L hL) (∑ j, F j)) :
    H.translationAverage L hL ((1 / 2 : ℝ) • (F 0 + F 1)) =
      (L : ℂ)⁻¹ • ∑ j, F j := by
  have h := pair_sum (F := fun j => H.translationAverage L hL (F j))
    (fun j => average_shift_two invariant (cov j))
  rw [average_sum, (H.translationAverage_eq_self_iff L hL invariant _).mpr fixed,
    ← H.translationAverage_add] at h
  have ne : (L : ℂ) ≠ 0 := by exact_mod_cast (H.positive L hL).ne'
  have scalar (c : ℂ) (M : H.Phys L hL) :
      H.translationAverage L hL (c • M) = c • H.translationAverage L hL M := by
    simp only [translationAverage, Matrix.mul_smul, Matrix.smul_mul, ← Finset.smul_sum]
    rw [smul_comm]
  rw [← Complex.coe_smul, scalar, Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_ofNat,
    one_div, ← inv_smul_smul₀ ne (H.translationAverage L hL _), h, smul_comm,
    inv_smul_smul₀ (by norm_num : (2 : ℂ) ≠ 0)]

end
end Lean4QIntegrability.PhysicalChainFamily
