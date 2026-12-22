module

public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Data.Nat.Dist
import Mathlib.Tactic.Linarith

/-! # Orthogonal block decompositions and finite bandwidth

The block labels form a linearly ordered interval. Blocks may have zero
rank and the distance is ordinary absolute difference, without wraparound.
All operator norms in this module are induced by the Euclidean norm. -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {n b c : ℕ}

/-- A finite orthogonal resolution of the identity. -/
structure BlockResolution (P : Fin n → Matrix ι ι ℂ) : Prop where
  hermitian : ∀ i, (P i).IsHermitian
  mul : ∀ i j, P i * P j = if i = j then P i else 0
  sum : ∑ i, P i = 1

/-- Blocks more than `b` labels apart vanish. -/
def Banded (P : Fin n → Matrix ι ι ℂ) (b : ℕ) (T : Matrix ι ι ℂ) : Prop :=
  ∀ i j, b < Nat.dist i.val j.val → P i * T * P j = 0

/-- Exponential weight at label `i` is `exp (t * i)`. -/
def bandWeight (P : Fin n → Matrix ι ι ℂ) (t : ℝ) : Matrix ι ι ℂ :=
  ∑ i, Real.exp (t * i.val) • P i

variable {P : Fin n → Matrix ι ι ℂ} {A B : Matrix ι ι ℂ}

theorem BlockResolution.mul_self (hP : BlockResolution P) (i : Fin n) : P i * P i = P i := by
  rw [hP.mul, ite_eq_left rfl]

theorem BlockResolution.norm_le_one (hP : BlockResolution P) (i : Fin n) : ‖P i‖ ≤ 1 := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self (P i)
  rw [(hP.hermitian i).eq, hP.mul_self] at h
  nlinarith [norm_nonneg (P i)]

omit [DecidableEq ι] in
theorem Banded.mono (h : Banded P b A) (le : b ≤ c) : Banded P c A :=
  fun i j far => h i j (le.trans_lt far)

theorem Banded.mul (hA : Banded P b A) (hB : Banded P c B) (hP : BlockResolution P) :
    Banded P (b + c) (A * B) := by
  intro i j far
  have eq : P i * (A * B) * P j = ∑ r, P i * A * P r * (B * P j) := by
    rw [← Finset.sum_mul, ← Finset.mul_sum, hP.sum, mul_one]
    simp only [mul_assoc]
  rw [eq]
  apply Finset.sum_eq_zero
  intro r _
  by_cases hi : b < Nat.dist i.val r.val
  · rw [hA i r hi, zero_mul]
  have hj : c < Nat.dist r.val j.val := by
    have tri := Nat.dist.triangle_inequality i.val r.val j.val
    omega
  rw [mul_assoc (P i * A), ← mul_assoc (P r), hB r j hj, mul_zero]

theorem Banded.conjTranspose (h : Banded P b A) (hP : BlockResolution P) :
    Banded P b A.conjTranspose := by
  intro i j far
  rw [Nat.dist_comm] at far
  have eq := congrArg Matrix.conjTranspose (h j i far)
  simpa only [Matrix.conjTranspose_mul, (hP.hermitian _).eq, Matrix.conjTranspose_zero,
    mul_assoc] using eq

theorem BlockResolution.bandWeight_mul (hP : BlockResolution P) (t : ℝ) (i : Fin n) :
    bandWeight P t * P i = Real.exp (t * i.val) • P i := by
  rw [bandWeight, Finset.sum_mul, Finset.sum_eq_single i]
  · rw [smul_mul_assoc, hP.mul_self]
  · intro j _ ne
    rw [smul_mul_assoc, hP.mul, ite_eq_right ne, smul_zero]
  · simp

theorem BlockResolution.mul_bandWeight (hP : BlockResolution P) (t : ℝ) (i : Fin n) :
    P i * bandWeight P t = Real.exp (t * i.val) • P i := by
  rw [bandWeight, Finset.mul_sum, Finset.sum_eq_single i]
  · rw [mul_smul_comm, hP.mul_self]
  · intro j _ ne
    rw [mul_smul_comm, hP.mul, ite_eq_right (Ne.symm ne), smul_zero]
  · simp

theorem BlockResolution.bandWeight_zero (hP : BlockResolution P) : bandWeight P 0 = 1 := by
  simpa only [bandWeight, zero_mul, Real.exp_zero, one_smul] using hP.sum

theorem BlockResolution.bandWeight_add (hP : BlockResolution P) (s t : ℝ) :
    bandWeight P (s + t) = bandWeight P s * bandWeight P t := by
  rw [bandWeight, show bandWeight P s = ∑ i, Real.exp (s * i.val) • P i from rfl,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [smul_mul_assoc, hP.mul_bandWeight, smul_smul, ← Real.exp_add, add_mul]

theorem BlockResolution.bandWeight_inv (hP : BlockResolution P) (t : ℝ) :
    (bandWeight P t)⁻¹ = bandWeight P (-t) := by
  apply Matrix.inv_eq_right_inv
  rw [← hP.bandWeight_add, add_neg_cancel, hP.bandWeight_zero]

theorem BlockResolution.bandWeight_isUnit (hP : BlockResolution P) (t : ℝ) :
    IsUnit (bandWeight P t) := by
  refine ⟨⟨bandWeight P t, bandWeight P (-t), ?_, ?_⟩, rfl⟩
  · rw [← hP.bandWeight_add, add_neg_cancel, hP.bandWeight_zero]
  · rw [← hP.bandWeight_add, neg_add_cancel, hP.bandWeight_zero]

end
end Lean4QIntegrability.MatrixPath
