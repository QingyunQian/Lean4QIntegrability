module

public import Lean4QIntegrability.Core.Blockade.BridgeEquiv
public import Lean4QIntegrability.Core.Matrix.HilbertProjection
public import Lean4QIntegrability.Core.Physical.Thermodynamic

/-! # Normalized Hilbert–Schmidt vectors of the physical ring -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath Physical
open scoped InnerProductSpace

/-- Column-major coordinates with the Euclidean norm. -/
abbrev HSFiber (L : ℕ) :=
  EuclideanSpace ℂ (Basis .periodic L × Basis .periodic L)

variable {L : ℕ}

/-- The normalizing factor is determined by the dimension of the physical ring. -/
def hsVector (X : Phys .periodic L) : HSFiber L :=
  (Real.sqrt (Fintype.card (Basis .periodic L)))⁻¹ • WithLp.toLp 2 X.vec

private theorem root_ne_zero (L : ℕ) :
    Real.sqrt (Fintype.card (Basis .periodic L)) ≠ 0 := by
  let : Nonempty (Basis .periodic L) := ⟨⟨fun _ => 0, fun _ _ => Or.inl rfl⟩⟩
  exact (Real.sqrt_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos)).ne'

/-- Linear equivalence with an explicit inverse, also for the one-dimensional ring. -/
def hsVectorEquiv (L : ℕ) : Phys .periodic L ≃ₗ[ℂ] HSFiber L where
  toFun := hsVector
  invFun v := Matrix.of fun a b => (Real.sqrt (Fintype.card (Basis .periodic L)) • v) (b, a)
  left_inv X := by
    ext i j
    change (Real.sqrt (Fintype.card (Basis .periodic L)) • hsVector X) (j, i) = X i j
    rw [hsVector, smul_inv_smul₀ (root_ne_zero L)]
    rfl
  right_inv v := by
    change (Real.sqrt (Fintype.card (Basis .periodic L)))⁻¹ •
      (Real.sqrt (Fintype.card (Basis .periodic L)) • v) = v
    rw [inv_smul_smul₀ (root_ne_zero L)]
  map_add' X Y := by
    rw [hsVector, hsVector, hsVector, Matrix.vec_add, WithLp.toLp_add, smul_add]
  map_smul' c X := by
    rw [hsVector, hsVector, Matrix.vec_smul, WithLp.toLp_smul, RingHom.id_apply, smul_comm]

@[simp] theorem hsVectorEquiv_apply (X : Phys .periodic L) :
    hsVectorEquiv L X = hsVector X := rfl

@[simp] theorem hsVector_zero : hsVector (0 : Phys .periodic L) = 0 :=
  (hsVectorEquiv L).map_zero

theorem hsVector_add (X Y : Phys .periodic L) :
    hsVector (X + Y) = hsVector X + hsVector Y := (hsVectorEquiv L).map_add X Y

theorem hsVector_sub (X Y : Phys .periodic L) :
    hsVector (X - Y) = hsVector X - hsVector Y := (hsVectorEquiv L).map_sub X Y

theorem hsVector_smul (c : ℂ) (X : Phys .periodic L) :
    hsVector (c • X) = c • hsVector X := (hsVectorEquiv L).map_smul c X

theorem inner_hsVector (X Y : Phys .periodic L) :
    ⟪hsVector X, hsVector Y⟫_ℂ = normalizedTrace (Xᴴ * Y) := by
  rw [hsVector, hsVector, ← Complex.coe_smul, ← Complex.coe_smul, inner_smul_left,
    inner_smul_right, EuclideanSpace.inner_toLp_toLp, dotProduct_comm,
    Matrix.star_vec_dotProduct_vec, Complex.conj_ofReal, ← mul_assoc, ← sq,
    ← Complex.ofReal_pow, inv_pow, Real.sq_sqrt (by positivity), Complex.ofReal_inv,
    Complex.ofReal_natCast, normalizedTrace, div_eq_inv_mul]

theorem norm_hsVector_sq (X : Phys .periodic L) : ‖hsVector X‖ ^ 2 = hsSquared X := by
  rw [hsSquared, ← inner_hsVector]
  exact (inner_self_eq_norm_sq (𝕜 := ℂ) (hsVector X)).symm

/-- A matrix acting on vectorizations acts in exactly the same way on
normalized vectors of a given length. -/
theorem toEuclideanLin_hsVector
    (T : Matrix (Basis .periodic L × Basis .periodic L) (Basis .periodic L × Basis .periodic L) ℂ)
    {X Y : Phys .periodic L} (h : T *ᵥ X.vec = Y.vec) :
    T.toEuclideanLin (hsVector X) = hsVector Y := by
  rw [hsVector, hsVector, ← Complex.coe_smul, ← Complex.coe_smul, map_smul]
  exact congrArg (_ • ·) (congrArg (WithLp.toLp 2) h)

end
end Lean4QIntegrability.Blockade
