module

public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.Basic.Complex.Basic

@[expose] public section

namespace Lean4QIntegrability.Physical
noncomputable section

variable {α β : Type*}

/-- The columns of `J` are physical basis vectors in the ambient space.
For an isometry this is the orthogonal projector onto their span. -/
def projector [Fintype β] (J : Matrix α β ℂ) : Matrix α α ℂ :=
  J * J.conjTranspose

theorem projector_hermitian [Fintype β] (J : Matrix α β ℂ) : (projector J).IsHermitian := by
  simp [projector, Matrix.IsHermitian]

variable [Fintype α]

/-- Compute the physical matrix of an ambient operator. -/
def compress (J : Matrix α β ℂ) : Matrix α α ℂ →ₗ[ℂ] Matrix β β ℂ where
  toFun A := J.conjTranspose * A * J
  map_add' _ _ := by rw [Matrix.mul_add, Matrix.add_mul]
  map_smul' _ _ := by rw [Matrix.mul_smul, Matrix.smul_mul]; rfl

theorem compress_apply (J : Matrix α β ℂ) (A : Matrix α α ℂ) :
    compress J A = J.conjTranspose * A * J := rfl

theorem compress_conjTranspose (J : Matrix α β ℂ) (A : Matrix α α ℂ) :
    compress J A.conjTranspose = (compress J A).conjTranspose := by
  simp [compress_apply, Matrix.mul_assoc]

theorem compress_hermitian (J : Matrix α β ℂ) {A : Matrix α α ℂ} (h : A.IsHermitian) :
    (compress J A).IsHermitian := by
  rw [Matrix.IsHermitian, ← compress_conjTranspose, h.eq]

@[simp] theorem compress_id [DecidableEq α] (A : Matrix α α ℂ) :
    compress (1 : Matrix α α ℂ) A = A := by
  simp [compress_apply]

theorem compress_one [DecidableEq α] [DecidableEq β] {J : Matrix α β ℂ}
    (hJ : J.conjTranspose * J = 1) : compress J 1 = 1 := by
  rw [compress_apply, Matrix.mul_one, hJ]

variable [Fintype β]

/-- Matrix multiplication on the physical space sums only over physical states. -/
theorem compress_mul (J : Matrix α β ℂ) (A B : Matrix α α ℂ) :
    compress J A * compress J B = compress J (A * projector J * B) := by
  simp only [compress_apply, projector, Matrix.mul_assoc]

variable [DecidableEq β] {J : Matrix α β ℂ}

theorem projector_mul_self (hJ : J.conjTranspose * J = 1) :
    projector J * projector J = projector J := by
  simp only [projector, Matrix.mul_assoc, ← Matrix.mul_assoc J.conjTranspose J,
    hJ, Matrix.one_mul]

theorem compress_extend (hJ : J.conjTranspose * J = 1) (Q : Matrix β β ℂ) :
    compress J (J * Q * J.conjTranspose) = Q := by
  rw [compress_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hJ, Matrix.one_mul,
    Matrix.mul_assoc, hJ, Matrix.mul_one]

end
end Lean4QIntegrability.Physical
