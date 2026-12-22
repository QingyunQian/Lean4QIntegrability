module

public import Lean4QIntegrability.Core.Matrix.BlockSchur
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Truncating a generator with exponential block decay

Compression to the blocks labeled at most `N` has a polynomial norm
bound. The omitted terms, after weighting on the right, are uniformly
small with exponential decay in `N`. -/

namespace Lean4QIntegrability.MatrixPath

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n : ℕ}
variable {P : Fin n → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} {C a p : ℝ}

/-- The compression, extended by zero on the higher blocks. -/
@[expose] public noncomputable def bandTruncation (P : Fin n → Matrix ι ι ℂ) (N : ℕ)
    (A : Matrix ι ι ℂ) : Matrix ι ι ℂ :=
  (∑ i : Fin n with i.val ≤ N, P i) * A * (∑ i : Fin n with i.val ≤ N, P i)

/-- The available decay pays for the linear prefactor, the cutoff and
the summable row or column, in equal shares. -/
@[expose] public noncomputable def bandTailRate (a p : ℝ) : ℝ :=
  min a (p / 2) / 3

@[expose] public noncomputable def bandTailBound (C a p : ℝ) : ℝ :=
  C * (1 + (bandTailRate a p)⁻¹) * (1 - Real.exp (-bandTailRate a p))⁻¹

public theorem bandTailRate_pos (ha : 0 < a) (hp : 0 < p) : 0 < bandTailRate a p := by
  unfold bandTailRate
  positivity

public theorem bandTailBound_nonneg (hC : 0 ≤ C) (ha : 0 < a) (hp : 0 < p) :
    0 ≤ bandTailBound C a p := by
  have h := bandTailRate_pos ha hp
  have hq : 0 < 1 - Real.exp (-bandTailRate a p) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_neg_of_pos h))
  unfold bandTailBound
  positivity

public theorem BlockResolution.block_bandTruncation (hP : BlockResolution P)
    (N : ℕ) (A : Matrix ι ι ℂ) (i j : Fin n) :
    P i * bandTruncation P N A * P j =
      if i.val ≤ N ∧ j.val ≤ N then P i * A * P j else 0 := by
  let Q := ∑ k : Fin n with k.val ≤ N, P k
  have left : P i * Q = if i.val ≤ N then P i else 0 := by
    simp only [Q, Finset.mul_sum, hP.mul, Finset.sum_ite_eq, Finset.mem_filter,
      Finset.mem_univ, true_and]
  have right : Q * P j = if j.val ≤ N then P j else 0 := by
    simp only [Q, Finset.sum_mul, hP.mul, Finset.sum_ite_eq', Finset.mem_filter,
      Finset.mem_univ, true_and]
  change P i * (Q * A * Q) * P j = _
  rw [← mul_assoc (P i), ← mul_assoc (P i), mul_assoc (P i * Q * A), left, right]
  by_cases hi : i.val ≤ N <;> by_cases hj : j.val ≤ N <;> simp [hi, hj]

public theorem BlockResolution.bandTruncation_skew (hP : BlockResolution P)
    (N : ℕ) (skew : star A = -A) :
    star (bandTruncation P N A) = -bandTruncation P N A := by
  have h : star (∑ i : Fin n with i.val ≤ N, P i) =
      ∑ i : Fin n with i.val ≤ N, P i := by
    rw [star_sum]
    exact Finset.sum_congr rfl fun i _ => (hP.hermitian i).isSelfAdjoint.star_eq
  rw [bandTruncation, star_mul, star_mul, h, skew, neg_mul, mul_neg, mul_assoc]

public theorem BlockResolution.banded_bandTruncation (hP : BlockResolution P)
    (N : ℕ) (A : Matrix ι ι ℂ) : Banded P N (bandTruncation P N A) := by
  intro i j far
  rw [hP.block_bandTruncation, ite_eq_right]
  unfold Nat.dist at far
  omega

public theorem BlockResolution.norm_bandTruncation_le (hP : BlockResolution P)
    (hC : 0 ≤ C) (ha : 0 < a)
    (bound : ∀ i j, ‖P i * A * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (N : ℕ) : ‖bandTruncation P N A‖ ≤ (2 * (N : ℝ) + 1) ^ 2 * C := by
  rw [sq, mul_assoc]
  apply (hP.banded_bandTruncation N A).norm_le hP (by positivity)
  intro i j
  rw [hP.block_bandTruncation]
  split
  · rename_i hi
    have le : 1 + (i.val : ℝ) + j.val ≤ 2 * (N : ℝ) + 1 := by
      exact_mod_cast (show 1 + i.val + j.val ≤ 2 * N + 1 by omega)
    apply (bound i j).trans
    refine (mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.mpr ?_)).trans ?_
    · exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
    · rw [mul_comm C]
      exact mul_le_mul_of_nonneg_right le hC
  · rw [norm_zero]
    positivity

private theorem prefactor {η x : ℝ} (hη : 0 < η) (hx : 0 ≤ x) :
    1 + x ≤ (1 + η⁻¹) * Real.exp (η * x) := by
  rw [add_mul, one_mul]
  refine add_le_add (Real.one_le_exp (mul_nonneg hη.le hx)) ?_
  rw [le_inv_mul_iff₀ hη]
  linarith only [Real.add_one_le_exp (η * x)]

private theorem tail_scalar (hC : 0 ≤ C) (ha : 0 < a) (hp : 0 < p)
    {i j k N : ℕ} (high : N ≤ i + j) (axis : k ≤ i + j) :
    C * (1 + (i : ℝ) + j) * Real.exp (-a * Nat.dist i j) * Real.exp (-p * j) ≤
      C * (1 + (bandTailRate a p)⁻¹) * Real.exp (-bandTailRate a p * N) *
        Real.exp (-bandTailRate a p * k) := by
  let η := bandTailRate a p
  have hη : 0 < η := bandTailRate_pos ha hp
  have h₁ : 3 * η ≤ a := by
    unfold η bandTailRate
    linarith only [min_le_left a (p / 2)]
  have h₂ : 6 * η ≤ p := by
    unfold η bandTailRate
    linarith only [min_le_right a (p / 2)]
  have tri : (i : ℝ) + j ≤ (Nat.dist i j : ℝ) + 2 * j := by
    exact_mod_cast (show i + j ≤ Nat.dist i j + 2 * j by unfold Nat.dist; omega)
  have axes : (N : ℝ) + k ≤ 2 * ((i : ℝ) + j) := by
    exact_mod_cast (show N + k ≤ 2 * (i + j) by omega)
  have e : η * ((i : ℝ) + j) + -a * Nat.dist i j + -p * j ≤ -η * N + -η * k := by
    linarith only [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℝ) (Nat.dist i j)),
      mul_le_mul_of_nonneg_right h₂ (Nat.cast_nonneg (α := ℝ) j),
      mul_le_mul_of_nonneg_left tri hη.le, mul_le_mul_of_nonneg_left axes hη.le]
  rw [add_assoc (1 : ℝ)]
  have pre := prefactor hη (by positivity : 0 ≤ (i : ℝ) + j)
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left pre hC) (Real.exp_pos _).le) (Real.exp_pos _).le).trans
  have h := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr e)
    (by positivity : 0 ≤ C * (1 + η⁻¹))
  rw [Real.exp_add, Real.exp_add, Real.exp_add] at h
  simpa only [mul_assoc, η] using h

private theorem finite_geometric_le {η : ℝ} (hη : 0 < η) (n : ℕ) :
    ∑ i : Fin n, Real.exp (-η * i.val) ≤ (1 - Real.exp (-η))⁻¹ := by
  have h := hasSum_geometric_of_lt_one (Real.exp_pos (-η)).le
    (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hη))
  have le := h.summable.sum_le_tsum (Finset.range n) (fun _ _ => by positivity)
  rw [h.tsum_eq] at le
  simpa only [← Fin.sum_univ_eq_sum_range, ← Real.exp_nat_mul, mul_comm (-η)] using le

private theorem weighted_tail_block (hP : BlockResolution P)
    (hC : 0 ≤ C) (ha : 0 < a) (hp : 0 < p)
    (bound : ∀ i j, ‖P i * A * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (N : ℕ) (i j k : Fin n) (axis : k.val ≤ i.val + j.val) :
    ‖P i * ((A - bandTruncation P N A) * bandWeight P (-p)) * P j‖ ≤
      C * (1 + (bandTailRate a p)⁻¹) * Real.exp (-bandTailRate a p * N) *
        Real.exp (-bandTailRate a p * k.val) := by
  have hη := bandTailRate_pos ha hp
  rw [mul_assoc (P i), mul_assoc (A - _), hP.bandWeight_mul, mul_smul_comm, mul_smul_comm,
    ← mul_assoc, mul_sub, sub_mul, hP.block_bandTruncation, norm_smul, Real.norm_eq_abs,
    abs_of_pos (Real.exp_pos _)]
  split
  · rw [sub_self, norm_zero, mul_zero]
    positivity
  · rw [sub_zero, mul_comm]
    exact (mul_le_mul_of_nonneg_right (bound i j) (Real.exp_pos _).le).trans
      (tail_scalar hC ha hp (by omega) axis)

private theorem sum_tail_le (hC : 0 ≤ C) (ha : 0 < a) (hp : 0 < p)
    (N : ℕ) (n : ℕ) :
    ∑ k : Fin n, C * (1 + (bandTailRate a p)⁻¹) * Real.exp (-bandTailRate a p * N) *
        Real.exp (-bandTailRate a p * k.val) ≤
      bandTailBound C a p * Real.exp (-bandTailRate a p * N) := by
  have hη := bandTailRate_pos ha hp
  rw [← Finset.mul_sum, bandTailBound]
  exact (mul_le_mul_of_nonneg_left (finite_geometric_le hη n)
    (by positivity : 0 ≤ C * (1 + (bandTailRate a p)⁻¹) *
      Real.exp (-bandTailRate a p * N))).trans (le_of_eq (by ring))

/-- Exponential right-weighted tail estimate. No skew-adjointness is
needed for the operator estimate itself. -/
public theorem BlockResolution.norm_sub_bandTruncation_mul_bandWeight_le
    (hP : BlockResolution P) (hC : 0 ≤ C) (ha : 0 < a) (hp : 0 < p)
    (bound : ∀ i j, ‖P i * A * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (N : ℕ) :
    ‖(A - bandTruncation P N A) * bandWeight P (-p)‖ ≤
      bandTailBound C a p * Real.exp (-bandTailRate a p * N) := by
  apply hP.norm_le_of_sums (mul_nonneg (bandTailBound_nonneg hC ha hp) (Real.exp_pos _).le)
  · intro i
    refine le_trans ?_ (sum_tail_le hC ha hp N n)
    exact Finset.sum_le_sum fun j _ => weighted_tail_block hP hC ha hp bound N i j j (by omega)
  · intro j
    refine le_trans ?_ (sum_tail_le hC ha hp N n)
    exact Finset.sum_le_sum fun i _ => weighted_tail_block hP hC ha hp bound N i j i (by omega)

end Lean4QIntegrability.MatrixPath
