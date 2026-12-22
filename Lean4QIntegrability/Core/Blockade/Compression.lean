module

public import Lean4QIntegrability.Core.Blockade.Basic

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L : ℕ} {b : Boundary}

/-- Keep the rows and columns indexed by legal configurations. -/
def compress (b : Boundary) (L : ℕ) : Op (Fin 2) (Fin L) →ₗ[ℂ] Phys b L where
  toFun A := A.submatrix Subtype.val Subtype.val
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

@[simp] theorem compress_one : compress b L 1 = 1 := by
  ext x y
  change (1 : Op (Fin 2) (Fin L)) x.val y.val = _
  simp [Matrix.one_apply, Subtype.val_inj]

theorem compress_hermitian {A : Op (Fin 2) (Fin L)} (h : A.IsHermitian) :
    (compress b L A).IsHermitian :=
  h.submatrix Subtype.val

@[simp] theorem compress_apply (A : Op (Fin 2) (Fin L)) (x y : Basis b L) :
    compress b L A x y = A x.val y.val := rfl

theorem compress_conjTranspose (A : Op (Fin 2) (Fin L)) :
    compress b L A.conjTranspose = (compress b L A).conjTranspose := rfl

/-- Inclusion of the physical basis into the full computational basis. -/
def inclusion (b : Boundary) (L : ℕ) : Matrix (Bits L) (Basis b L) ℂ :=
  (1 : Op (Fin 2) (Fin L)).submatrix id Subtype.val

/-- The orthogonal projection onto the span of legal configurations. -/
def projector (b : Boundary) (L : ℕ) : Op (Fin 2) (Fin L) :=
  inclusion b L * (inclusion b L).conjTranspose

theorem compress_eq (A : Op (Fin 2) (Fin L)) :
    compress b L A = (inclusion b L).conjTranspose * A * inclusion b L := by
  ext x y
  simp [inclusion, Matrix.mul_apply, Matrix.one_apply]

@[simp] theorem inclusion_isometry :
    (inclusion b L).conjTranspose * inclusion b L = 1 := by
  simpa only [compress_eq, Matrix.mul_one] using (compress_one (b := b) (L := L))

theorem projector_hermitian : (projector b L).IsHermitian := by
  simp [Matrix.IsHermitian, projector]

@[simp] theorem projector_mul_self : projector b L * projector b L = projector b L := by
  simp only [projector, Matrix.mul_assoc, ← Matrix.mul_assoc (inclusion b L).conjTranspose
    (inclusion b L), inclusion_isometry, Matrix.one_mul]

/-- Extending by zero and then compressing recovers the whole physical operator. -/
@[simp] theorem compress_extend (Q : Phys b L) :
    compress b L (inclusion b L * Q * (inclusion b L).conjTranspose) = Q := by
  rw [compress_eq, ← Matrix.mul_assoc, ← Matrix.mul_assoc, inclusion_isometry,
    Matrix.one_mul, Matrix.mul_assoc, inclusion_isometry, Matrix.mul_one]

/-- The intermediate state is summed only over legal configurations. -/
theorem compress_mul (A B : Op (Fin 2) (Fin L)) :
    compress b L A * compress b L B = compress b L (A * projector b L * B) := by
  simp only [compress_eq, projector, Matrix.mul_assoc]

/-- Every legal input has output supported on legal configurations. -/
def Preserves (b : Boundary) (A : Op (Fin 2) (Fin L)) : Prop :=
  projector b L * (A * inclusion b L) = A * inclusion b L

theorem compress_mul_of_preserves (A : Op (Fin 2) (Fin L)) {B : Op (Fin 2) (Fin L)}
    (h : Preserves b B) :
    compress b L A * compress b L B = compress b L (A * B) := by
  rw [compress_mul]
  simp only [compress_eq, Matrix.mul_assoc, show projector b L * (B * inclusion b L) =
    B * inclusion b L from h]

theorem compress_commutator {A B : Op (Fin 2) (Fin L)} (hA : Preserves b A)
    (hB : Preserves b B) :
    compress b L (A * B - B * A) =
      compress b L A * compress b L B - compress b L B * compress b L A := by
  rw [map_sub, compress_mul_of_preserves A hB, compress_mul_of_preserves B hA]

theorem projector_eq_diagonal :
    projector b L = Matrix.diagonal (fun x : Bits L => if Legal b x then 1 else 0) := by
  ext x y
  rw [projector, Matrix.mul_apply]
  by_cases hx : Legal b x
  · rw [Finset.sum_eq_single_of_mem (⟨x, hx⟩ : Basis b L) (Finset.mem_univ _)]
    · simp [inclusion, Matrix.one_apply, Matrix.diagonal_apply, hx, eq_comm]
    · intro z _ hz
      have h : x ≠ z.val := fun he => hz (Subtype.ext he.symm)
      simp [inclusion, Matrix.one_apply, h]
  · rw [Finset.sum_eq_zero]
    · simp [Matrix.diagonal_apply, hx]
    · intro z _
      have h : x ≠ z.val := fun he => hx (he.symm ▸ z.property)
      simp [inclusion, Matrix.one_apply, h]

theorem preserves_iff (A : Op (Fin 2) (Fin L)) :
    Preserves b A ↔ ∀ x y : Bits L, ¬Legal b x → Legal b y → A x y = 0 := by
  have he (x : Bits L) (y : Basis b L) : (A * inclusion b L) x y = A x y.val := by
    simp [Matrix.mul_apply, inclusion, Matrix.one_apply]
  rw [Preserves, projector_eq_diagonal, ← Matrix.ext_iff]
  simp only [Matrix.diagonal_mul, he]
  constructor
  · intro h x y hx hy
    simpa only [ite_eq_right hx, zero_mul] using (h x ⟨y, hy⟩).symm
  · intro h x y
    by_cases hx : Legal b x
    · simp [hx]
    · simp [hx, h x y.val hx y.property]

end
end Lean4QIntegrability.Blockade
