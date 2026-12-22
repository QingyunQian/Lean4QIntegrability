module

public import Lean4QIntegrability.Core.Physical.Thermodynamic
public import Lean4QIntegrability.Core.Physical.Translation
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lean4QIntegrability

namespace Physical

variable {ι κ : Type*} [Fintype ι]

theorem hsSquared_smul (z : ℂ) (A : Matrix ι ι ℂ) :
    hsSquared (z • A) = Complex.normSq z * hsSquared A := by
  simp only [hsSquared_eq, Matrix.smul_apply, smul_eq_mul, map_mul, ← Finset.mul_sum,
    mul_div_assoc]

private theorem normSq_sum_le (s : Finset κ) (f : κ → ℂ) :
    Complex.normSq (∑ k ∈ s, f k) ≤ s.card * ∑ k ∈ s, Complex.normSq (f k) := by
  simp only [Complex.normSq_eq_norm_sq]
  calc
    _ ≤ (∑ k ∈ s, ‖f k‖) ^ 2 := by gcongr; exact norm_sum_le _ _
    _ ≤ _ := by
      simpa using Finset.sum_mul_sq_le_sq_mul_sq s (fun _ => (1 : ℝ)) (fun k => ‖f k‖)

/-- Cauchy–Schwarz for a finite sum with the same physical trace at each summand. -/
theorem hsSquared_sum_le (s : Finset κ) (A : κ → Matrix ι ι ℂ) :
    hsSquared (∑ k ∈ s, A k) ≤ s.card * ∑ k ∈ s, hsSquared (A k) := by
  simp only [hsSquared_eq, Matrix.sum_apply]
  calc
    _ ≤ (∑ i, ∑ j, (s.card : ℝ) * ∑ k ∈ s, Complex.normSq (A k j i)) / Fintype.card ι := by
      apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
      exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ =>
        normSq_sum_le s (fun k => A k j i)
    _ = _ := by
      have rearrange (i : ι) :
          (∑ j, ∑ k ∈ s, Complex.normSq (A k j i)) =
          ∑ k ∈ s, ∑ j, Complex.normSq (A k j i) := Finset.sum_comm
      simp only [← Finset.mul_sum, rearrange, div_eq_mul_inv, ← Finset.sum_mul]
      rw [Finset.sum_comm, mul_assoc]

theorem hsSquared_add_le (A B : Matrix ι ι ℂ) :
    hsSquared (A + B) ≤ 2 * (hsSquared A + hsSquared B) := by
  simpa [Fin.sum_univ_two] using hsSquared_sum_le Finset.univ ![A, B]

theorem hsSquared_conjugate [DecidableEq ι] {U : Matrix ι ι ℂ}
    (hU : U.conjTranspose * U = 1) (A : Matrix ι ι ℂ) :
    hsSquared (U * A * U.conjTranspose) = hsSquared A := by
  have product : (U * A * U.conjTranspose).conjTranspose * (U * A * U.conjTranspose) =
      U * (A.conjTranspose * A) * U.conjTranspose := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
    simp only [Matrix.mul_assoc, ← Matrix.mul_assoc U.conjTranspose U, hU, Matrix.one_mul]
  simp only [hsSquared, normalizedTrace, product]
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]

end Physical

namespace PhysicalChainFamily

variable (H : PhysicalChainFamily .periodic) (L : ℕ) (hL : L ∈ H.sizes)

theorem translationAverage_add (A B : H.Phys L hL) :
    H.translationAverage L hL (A + B) =
      H.translationAverage L hL A + H.translationAverage L hL B := by
  simp only [translationAverage, Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib, smul_add]

/-- Averaging conjugates does not increase the squared normalized Hilbert–Schmidt norm. -/
theorem hsSquared_translationAverage_le (invariant : H.ShiftInvariant L hL) (A : H.Phys L hL) :
    Physical.hsSquared (H.translationAverage L hL A) ≤ Physical.hsSquared A := by
  let U := H.translation L hL
  obtain ⟨left, right⟩ := H.translation_unitary L hL invariant
  have comm : Commute U.conjTranspose U := left.trans right.symm
  have unitary (j : ℕ) : (U ^ j).conjTranspose * U ^ j = 1 := by
    rw [Matrix.conjTranspose_pow, ← comm.mul_pow, left, one_pow]
  let f (j : ℕ) := U ^ j * A * (U ^ j).conjTranspose
  have fixed (j : ℕ) : Physical.hsSquared (f j) = Physical.hsSquared A :=
    Physical.hsSquared_conjugate (unitary j) A
  rw [translationAverage, Physical.hsSquared_smul]
  refine (mul_le_mul_of_nonneg_left (Physical.hsSquared_sum_le (Finset.range L) f)
    (Complex.normSq_nonneg _)).trans ?_
  simp only [fixed, Finset.card_range, Finset.sum_const, nsmul_eq_mul, map_inv₀,
    Complex.normSq_natCast]
  have pos : (0 : ℝ) < L := by exact_mod_cast H.positive L hL
  field_simp
  exact le_rfl

end PhysicalChainFamily
end Lean4QIntegrability
