module

public import Lean4QIntegrability.Core.Blockade.SplitEnergyTerm
public import Lean4QIntegrability.Core.Blockade.Translation
public import Lean4QIntegrability.Core.Blockade.LayerStep
public import Lean4QIntegrability.Core.Matrix.Symmetry

/-! # Two-site covariance of the logarithm densities -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {L : ℕ} [NeZero L] {u : ℝ}

private theorem shift_two_unitary :
    translation L ^ 2 ∈ Matrix.unitaryGroup (Basis .periodic L) ℂ := by
  have one : translation L ∈ Matrix.unitaryGroup (Basis .periodic L) ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr translation_unitary
  exact pow_mem one 2

private theorem shift_two_even (even : Even L) :
    evenFlips L * translation L ^ 2 = translation L ^ 2 * evenFlips L := by
  symm
  rw [pow_two, mul_assoc, translation_evenFlips even, ← mul_assoc, translation_oddFlips even,
    mul_assoc]

private theorem shift_two_odd (even : Even L) :
    oddFlips L * translation L ^ 2 = translation L ^ 2 * oddFlips L := by
  symm
  rw [pow_two, mul_assoc, translation_oddFlips even, ← mul_assoc, translation_evenFlips even,
    mul_assoc]

private theorem shift_two_flip (j : Fin L) :
    translation L ^ 2 * flip .periodic j = flip .periodic (j + 2) * translation L ^ 2 := by
  rw [pow_two, mul_assoc, translation_flip, ← mul_assoc, translation_flip, mul_assoc,
    add_assoc, show (1 : Fin L) + 1 = 2 by
      apply Fin.ext
      change (1 % L + 1 % L) % L = 2 % L
      simp]

private theorem shift_two_parity (even : Even L) (j : Fin L) :
    Even (j + 2).val ↔ Even j.val := by
  have add : (j + 2).val = (j.val + 2) % L := by
    change (j.val + 2 % L) % L = _
    simp
  rw [Nat.even_iff, Nat.even_iff, add, Nat.mod_mod_of_dvd _ (even_iff_two_dvd.mp even)]
  omega

private theorem shift_two_adjoint {A B : Phys .periodic L}
    (eq : translation L ^ 2 * A = B * translation L ^ 2) :
    translation L ^ 2 * star A = star B * translation L ^ 2 := by
  let U := translation L ^ 2
  have left : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp shift_two_unitary
  have right : U * star U = 1 := Matrix.mem_unitaryGroup_iff.mp shift_two_unitary
  have h : star A * star U = star U * star B := by
    rw [← star_mul, ← star_mul]
    exact congrArg star eq
  calc
    U * star A = U * (star A * star U) * U := by rw [mul_assoc, mul_assoc, left, mul_one]
    _ = star B * U := by rw [h, ← mul_assoc, right, one_mul]

private theorem shift_two_mul {A B C D : Phys .periodic L}
    (ab : translation L ^ 2 * A = B * translation L ^ 2)
    (cd : translation L ^ 2 * C = D * translation L ^ 2) :
    translation L ^ 2 * (A * C) = B * D * translation L ^ 2 := by
  rw [← mul_assoc, ab, mul_assoc, cd, ← mul_assoc]

private theorem shift_two_product (even : Even L) (u : ℝ) :
    let D := splitProduct (evenFlips L) (oddFlips L) u
    translation L ^ 2 * D = D * translation L ^ 2 :=
  (intertwine_splitProduct (evenFlips_hermitian L) (oddFlips_hermitian L)
    (evenFlips_hermitian L) (oddFlips_hermitian L)
    (shift_two_even even) (shift_two_odd even) u).symm

theorem translation_sq_splitProductTerm (even : Even L) (j : Fin L) (u : ℝ) :
    translation L ^ 2 * splitProductTerm L u j =
      splitProductTerm L u (j + 2) * translation L ^ 2 := by
  have d := shift_two_product even u
  dsimp only at d
  simp only [splitProductTerm, shift_two_parity even, Matrix.mul_smul, Matrix.smul_mul]
  split
  · rw [← mul_assoc, shift_two_flip, mul_assoc, d, ← mul_assoc]
  rw [← mul_assoc, d, mul_assoc, shift_two_flip, ← mul_assoc]

theorem translation_sq_splitPositiveTerm (even : Even L) (j : Fin L) (u : ℝ) :
    translation L ^ 2 * splitPositiveTerm j u =
      splitPositiveTerm (j + 2) u * translation L ^ 2 := by
  have d := shift_two_product even u
  dsimp only at d
  have e := translation_sq_splitProductTerm even j u
  simp only [splitPositiveTerm, mul_add, add_mul]
  exact congrArg₂ (· + ·) (shift_two_mul e (shift_two_adjoint d))
    (shift_two_mul d (shift_two_adjoint e))

theorem translation_sq_splitLogTerm (even : Even L) (j : Fin L) (hu : 0 ≤ u) :
    translation L ^ 2 * splitLogTerm j u = splitLogTerm (j + 2) u * translation L ^ 2 := by
  have hd := (contDiff_splitProduct (evenFlips L) (oddFlips L)).continuous
  have hs : Continuous (splitPositive (evenFlips L) (oddFlips L)) := hd.mul hd.star
  have unit : IsUnit (translation L ^ 2) :=
    ⟨⟨_, star (translation L ^ 2), Matrix.mem_unitaryGroup_iff.mp shift_two_unitary,
      Matrix.mem_unitaryGroup_iff'.mp shift_two_unitary⟩, rfl⟩
  refine intertwine_averagedLogTerm hs (splitPositive_posDef _ _)
    (continuous_splitPositiveTerm j) (continuous_splitPositiveTerm (j + 2)) unit ?_
    (translation_sq_splitPositiveTerm even j) hu
  intro v
  exact (intertwine_splitPositive (evenFlips_hermitian L) (oddFlips_hermitian L)
    (evenFlips_hermitian L) (oddFlips_hermitian L)
    (shift_two_even even) (shift_two_odd even) v).symm

/-- The individual terms only need covariance by a full two-site cell. -/
theorem translation_sq_splitEnergyTerm (even : Even L) (j : Fin L) (hu : 0 ≤ u) :
    translation L ^ 2 * splitEnergyTerm j u hu =
      splitEnergyTerm (j + 2) u hu * translation L ^ 2 := by
  have h := (intertwine_splitTransport (evenFlips_hermitian L) (oddFlips_hermitian L)
    (evenFlips_hermitian L) (oddFlips_hermitian L)
    (shift_two_even even) (shift_two_odd even) u hu).symm
  exact shift_two_mul (shift_two_mul (shift_two_adjoint h)
    (translation_sq_splitLogTerm even j hu)) h

end
end Lean4QIntegrability.Blockade
