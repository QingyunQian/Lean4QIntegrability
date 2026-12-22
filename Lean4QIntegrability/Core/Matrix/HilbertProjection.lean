module

public import Lean4QIntegrability.Core.Matrix.BlockBand
public import Mathlib.LinearAlgebra.Matrix.Vec
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Matrix.Hermitian

/-! # Orthogonal projections onto column-vectorized operator subspaces -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Column-major vectorization as a linear map into Euclidean space. -/
def euclideanVec : Matrix ι ι ℂ →ₗ[ℂ] EuclideanSpace ℂ (ι × ι) where
  toFun X := (EuclideanSpace.equiv (ι × ι) ℂ).symm X.vec
  map_add' X Y := by simp [Matrix.vec_add]
  map_smul' c X := by simp [Matrix.vec_smul]

/-- Orthogonal projection in column-vector coordinates for the
Hilbert–Schmidt inner product on matrices. -/
def hproj (V : Submodule ℂ (Matrix ι ι ℂ)) : Matrix (ι × ι) (ι × ι) ℂ :=
  Matrix.toEuclideanLin.symm (V.map euclideanVec).starProjection.toLinearMap

variable (V W : Submodule ℂ (Matrix ι ι ℂ))

theorem hproj_hermitian : (hproj V).IsHermitian := by
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, hproj, LinearEquiv.apply_symm_apply]
  exact Submodule.starProjection_isSymmetric _

private theorem hproj_action (v : ι × ι → ℂ) :
    (EuclideanSpace.equiv (ι × ι) ℂ).symm (hproj V *ᵥ v) =
      (V.map euclideanVec).starProjection ((EuclideanSpace.equiv (ι × ι) ℂ).symm v) := by
  change (hproj V).toEuclideanLin _ = _
  rw [hproj, LinearEquiv.apply_symm_apply]
  rfl

theorem hproj_range (v : ι × ι → ℂ) :
    ∃ X ∈ V, hproj V *ᵥ v = X.vec := by
  have mem := (V.map euclideanVec).starProjection_apply_mem
    ((EuclideanSpace.equiv (ι × ι) ℂ).symm v)
  rw [← hproj_action] at mem
  obtain ⟨X, hX, eq⟩ := mem
  exact ⟨X, hX, (EuclideanSpace.equiv (ι × ι) ℂ).symm.injective eq.symm⟩

theorem hproj_fixed_iff (X : Matrix ι ι ℂ) : hproj V *ᵥ X.vec = X.vec ↔ X ∈ V := by
  constructor
  · intro eq
    obtain ⟨Y, hY, eq'⟩ := hproj_range V X.vec
    exact (Matrix.vec_inj.mp (eq'.symm.trans eq)) ▸ hY
  intro hX
  apply (EuclideanSpace.equiv (ι × ι) ℂ).symm.injective
  rw [hproj_action, Submodule.starProjection_eq_self_iff]
  exact ⟨X, hX, rfl⟩

theorem hproj_top : hproj (⊤ : Submodule ℂ (Matrix ι ι ℂ)) = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [Matrix.one_mulVec]
  obtain ⟨X, eq⟩ := (Matrix.vec_bijective (m := ι) (n := ι) (R := ℂ)).surjective
    (Pi.single j 1)
  rw [← eq]
  exact (hproj_fixed_iff _ X).mpr (Submodule.mem_top)

variable {V W}

theorem hproj_mul_of_ge (h : W ≤ V) : hproj V * hproj W = hproj W := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec]
  obtain ⟨X, hX, eq⟩ := hproj_range W (Pi.single j 1)
  rw [eq, hproj_fixed_iff]
  exact h hX

theorem hproj_mul_of_le (h : V ≤ W) : hproj V * hproj W = hproj V := by
  have eq := congrArg Matrix.conjTranspose (hproj_mul_of_ge h)
  rwa [Matrix.conjTranspose_mul, (hproj_hermitian V).eq, (hproj_hermitian W).eq] at eq

variable {F : ℕ → Submodule ℂ (Matrix ι ι ℂ)}

theorem hproj_mul (mono : Monotone F) (i j : ℕ) :
    hproj (F i) * hproj (F j) = hproj (F (min i j)) := by
  rcases le_total i j with le | le
  · rw [min_eq_left le, hproj_mul_of_le (mono le)]
  rw [min_eq_right le, hproj_mul_of_ge (mono le)]

/-- An operator taking a subspace to another produces no component
orthogonal to its target after projecting the input. -/
theorem hproj_mul_of_maps {T : Matrix (ι × ι) (ι × ι) ℂ}
    (maps : ∀ X ∈ V, ∃ Y ∈ W, T *ᵥ X.vec = Y.vec) :
    hproj W * T * hproj V = T * hproj V := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  obtain ⟨X, hX, eq⟩ := hproj_range V (Pi.single j 1)
  obtain ⟨Y, hY, image⟩ := maps X hX
  rw [eq, image, hproj_fixed_iff]
  exact hY

end
end Lean4QIntegrability.MatrixPath
