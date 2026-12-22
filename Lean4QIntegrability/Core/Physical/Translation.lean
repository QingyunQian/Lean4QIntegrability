module

public import Lean4QIntegrability.Core.Physical.Family
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Matrix.PEquiv

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

namespace Chain

variable (d : ℕ) {L : ℕ}

/-- Pull an output word back to its input under a one-site shift to the right. -/
def shiftWord (L : ℕ) [NeZero L] : Equiv.Perm (Fin L → Fin d) where
  toFun x i := x (i + 1)
  invFun x i := x (i - 1)
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

/-- Right translation of kets on the full ring. Rows index output words. -/
def translation (hL : 0 < L) : Op (Fin d) (Fin L) :=
  letI : NeZero L := ⟨hL.ne'⟩
  (shiftWord d L).toPEquiv.toMatrix

theorem translation_unitary (hL : 0 < L) :
    (translation d hL).conjTranspose * translation d hL = 1 ∧
    translation d hL * (translation d hL).conjTranspose = 1 := by
  let : NeZero L := ⟨hL.ne'⟩
  let e := shiftWord d L
  change ((e.toPEquiv.toMatrix : Op (Fin d) (Fin L)).conjTranspose * e.toPEquiv.toMatrix = 1) ∧
    (e.toPEquiv.toMatrix * (e.toPEquiv.toMatrix : Op (Fin d) (Fin L)).conjTranspose = 1)
  constructor
  · rw [PEquiv.mul_toMatrix_toPEquiv]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, e.apply_symm_apply, Matrix.one_apply]
    by_cases h : x = y <;> simp [h, Ne.symm]
  · rw [PEquiv.toMatrix_toPEquiv_mul]
    ext x y
    simp only [Matrix.submatrix_apply, Matrix.conjTranspose_apply, id_eq, PEquiv.toMatrix_apply,
      Equiv.toPEquiv_apply, Option.mem_def, Option.some.injEq, e.injective.eq_iff, Matrix.one_apply]
    by_cases h : x = y <;> simp [h, Ne.symm]

theorem translation_pow_apply (hL : 0 < L) (n : ℕ) (x y : Fin L → Fin d) :
    (translation d hL ^ n) x y = if (fun i => x (offset i n)) = y then 1 else 0 := by
  let : NeZero L := ⟨hL.ne'⟩
  induction n generalizing x with
  | zero =>
    have h (i : Fin L) : offset i 0 = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    simp [Matrix.one_apply, h]
  | succ n ih =>
    rw [pow_succ', translation, PEquiv.toMatrix_toPEquiv_mul, Matrix.submatrix_apply, id_eq]
    have step (i : Fin L) : offset i n + 1 = offset i (n + 1) := by
      apply Fin.ext
      change ((i.val + n) % L + 1 % L) % L = (i.val + (n + 1)) % L
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    exact (ih (shiftWord d L x)).trans (by simp [shiftWord, step])

theorem translation_pow (hL : 0 < L) : translation d hL ^ L = 1 := by
  ext x y
  have h (i : Fin L) : offset i L = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  simp [translation_pow_apply, Matrix.one_apply, h]

end Chain

namespace Physical

variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq β] {J : Matrix α β ℂ}
  (hJ : J.conjTranspose * J = 1) {A : Matrix α α ℂ}

include hJ

theorem intertwine_compress (h : Commute (projector J) A) :
    J * compress J A = A * J := by
  rw [compress_apply, ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  change projector J * A * J = _
  rw [h.eq, Matrix.mul_assoc]
  simp [projector, Matrix.mul_assoc, hJ]

theorem compress_mul_of_commute (h : Commute (projector J) A) (B : Matrix α α ℂ) :
    compress J B * compress J A = compress J (B * A) := by
  rw [compress_apply J B, Matrix.mul_assoc, intertwine_compress hJ h, compress_apply,
    Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]

theorem compress_pow [DecidableEq α] (h : Commute (projector J) A) (n : ℕ) :
    compress J A ^ n = compress J (A ^ n) := by
  induction n with
  | zero => simp [compress_one hJ]
  | succ n ih => rw [pow_succ, ih, compress_mul_of_commute hJ h, pow_succ]

end Physical

namespace PhysicalChainFamily

variable (H : PhysicalChainFamily .periodic) (L : ℕ) (hL : L ∈ H.sizes)

/-- Invariance of the physical subspace at one allowed length. -/
def ShiftInvariant : Prop :=
  Commute (Physical.projector (H.J L hL)) (Chain.translation H.dim (H.positive L hL))

/-- Compression of the full right translation with the specified embedding. -/
def translation : H.Phys L hL :=
  H.compress L hL (Chain.translation H.dim (H.positive L hL))

theorem translation_unitary (h : H.ShiftInvariant L hL) :
    (H.translation L hL).conjTranspose * H.translation L hL = 1 ∧
    H.translation L hL * (H.translation L hL).conjTranspose = 1 := by
  let U := Chain.translation H.dim (H.positive L hL)
  let J := H.J L hL
  have comm : Commute (Physical.projector J) U := h
  have adj : Commute (Physical.projector J) U.conjTranspose := by
    have eq := congrArg Matrix.conjTranspose comm.eq
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      (Physical.projector_hermitian J).eq] at eq
    exact eq.symm
  obtain ⟨left, right⟩ := Chain.translation_unitary H.dim (H.positive L hL)
  change (Physical.compress J U).conjTranspose * Physical.compress J U = 1 ∧
    Physical.compress J U * (Physical.compress J U).conjTranspose = 1
  rw [← Physical.compress_conjTranspose, Physical.compress_mul_of_commute (H.isometry L hL) comm,
    Physical.compress_mul_of_commute (H.isometry L hL) adj, left, right,
    Physical.compress_one (H.isometry L hL)]
  exact ⟨rfl, rfl⟩

theorem translation_pow (h : H.ShiftInvariant L hL) : H.translation L hL ^ L = 1 := by
  unfold translation compress
  rw [Physical.compress_pow (H.isometry L hL) h, Chain.translation_pow,
    Physical.compress_one (H.isometry L hL)]

/-- Translate a physical operator around the ring and divide by the length. -/
def translationAverage (Y : H.Phys L hL) : H.Phys L hL :=
  (L : ℂ)⁻¹ • ∑ j ∈ Finset.range L,
    H.translation L hL ^ j * Y * (H.translation L hL ^ j).conjTranspose

end PhysicalChainFamily
end
end Lean4QIntegrability
