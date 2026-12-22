module

public import Lean4QIntegrability.Core.Matrix.HilbertProjection
public import Lean4QIntegrability.Core.Physical.Thermodynamic

/-! # Projection in matrix coordinates and the normalized pairing -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix Physical

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  (V : Submodule ℂ (Matrix ι ι ℂ)) (X : Matrix ι ι ℂ)

/-- The projected matrix in the same row and column convention as its input. -/
def hprojMatrix : Matrix ι ι ℂ :=
  Matrix.of fun a b => (hproj V *ᵥ X.vec) (b, a)

theorem hprojMatrix_vec : (hprojMatrix V X).vec = hproj V *ᵥ X.vec := rfl

theorem hprojMatrix_mem : hprojMatrix V X ∈ V := by
  obtain ⟨Y, hY, eq⟩ := hproj_range V X.vec
  rw [show hprojMatrix V X = Y from Matrix.vec_inj.mp eq]
  exact hY

/-- Testing against a vector in the projected subspace removes the projection. -/
theorem hprojMatrix_pairing {Y : Matrix ι ι ℂ} (hY : Y ∈ V) :
    normalizedTrace (Yᴴ * hprojMatrix V X) = normalizedTrace (Yᴴ * X) := by
  have eq := congrArg star ((hproj_fixed_iff V Y).mpr hY)
  rw [Matrix.star_mulVec, (hproj_hermitian V).eq] at eq
  rw [normalizedTrace, normalizedTrace, ← Matrix.star_vec_dotProduct_vec,
    ← Matrix.star_vec_dotProduct_vec, hprojMatrix_vec, Matrix.dotProduct_mulVec, eq]

end
end Lean4QIntegrability.MatrixPath
