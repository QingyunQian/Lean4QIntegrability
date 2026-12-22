module

public import Lean4QIntegrability.Core.Matrix.HilbertProjection
public import Lean4QIntegrability.Core.Matrix.HSAdjoint

/-! # Finite bands from growth of nested matrix subspaces -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Matrix
open scoped Matrix.Norms.L2Operator

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The first block projects onto the initial space. Every later block
is the difference of two consecutive cumulative projections. -/
def hprojBlock (F : ℕ → Submodule ℂ (Matrix ι ι ℂ)) (n : ℕ) (r : Fin (n + 1)) :
    Matrix (ι × ι) (ι × ι) ℂ :=
  hproj (F r.val) - if r.val = 0 then 0 else hproj (F (r.val - 1))

variable {F : ℕ → Submodule ℂ (Matrix ι ι ℂ)} {n b : ℕ}

theorem hprojBlock_zero (F : ℕ → Submodule ℂ (Matrix ι ι ℂ)) (n : ℕ) :
    hprojBlock F n 0 = hproj (F 0) := by simp [hprojBlock]

theorem hprojBlock_succ (F : ℕ → Submodule ℂ (Matrix ι ι ℂ)) (r : Fin n) :
    hprojBlock F n r.succ = hproj (F (r.val + 1)) - hproj (F r.val) := by simp [hprojBlock]

theorem hprojBlock_hermitian (F : ℕ → Submodule ℂ (Matrix ι ι ℂ)) (r : Fin (n + 1)) :
    (hprojBlock F n r).IsHermitian := by
  cases r using Fin.cases with
  | zero =>
    rw [hprojBlock_zero]
    exact hproj_hermitian _
  | succ r =>
    rw [hprojBlock_succ]
    exact (hproj_hermitian _).sub (hproj_hermitian _)

theorem hproj_mul_block (mono : Monotone F) (k : ℕ) (r : Fin (n + 1)) :
    hproj (F k) * hprojBlock F n r =
      if r.val ≤ k then hprojBlock F n r else 0 := by
  cases r using Fin.cases with
  | zero => simp [hprojBlock_zero, hproj_mul mono]
  | succ j =>
    rw [hprojBlock_succ, Matrix.mul_sub, hproj_mul mono, hproj_mul mono, Fin.val_succ]
    split
    · rw [min_eq_right (by omega), min_eq_right (by omega)]
    rw [min_eq_left (by omega), min_eq_left (by omega), sub_self]

theorem hprojBlock_mul_proj (mono : Monotone F) (r : Fin (n + 1)) (k : ℕ) :
    hprojBlock F n r * hproj (F k) =
      if r.val ≤ k then hprojBlock F n r else 0 := by
  have eq := congrArg Matrix.conjTranspose (hproj_mul_block mono k r)
  rw [Matrix.conjTranspose_mul, (hproj_hermitian _).eq, (hprojBlock_hermitian _ _).eq] at eq
  split_ifs at eq ⊢ <;> simpa only [Matrix.conjTranspose_zero,
    (hprojBlock_hermitian _ _).eq] using eq

theorem hprojBlock_mul (mono : Monotone F) (r s : Fin (n + 1)) :
    hprojBlock F n r * hprojBlock F n s = if r = s then hprojBlock F n r else 0 := by
  by_cases eq : r = s
  · subst s
    conv_lhs => lhs; unfold hprojBlock
    rw [Matrix.sub_mul, hproj_mul_block mono, ite_eq_left (le_refl _), ite_eq_left rfl]
    by_cases start : r.val = 0
    · rw [ite_eq_left start, Matrix.zero_mul, sub_zero]
    rw [ite_eq_right start, hproj_mul_block mono, ite_eq_right (by omega), sub_zero]
  rw [ite_eq_right eq]
  conv_lhs => lhs; unfold hprojBlock
  rw [Matrix.sub_mul, hproj_mul_block mono]
  by_cases start : r.val = 0
  · rw [ite_eq_left start, Matrix.zero_mul, ite_eq_right (by omega), sub_zero]
  rw [ite_eq_right start, hproj_mul_block mono]
  split_ifs <;> first | exact sub_self _ | omega

theorem hprojBlock_sum (F : ℕ → Submodule ℂ (Matrix ι ι ℂ)) (n : ℕ) :
    ∑ r, hprojBlock F n r = hproj (F n) := by
  let step (k : ℕ) := hproj (F k) - if k = 0 then 0 else hproj (F (k - 1))
  change (∑ r : Fin (n + 1), step r.val) = hproj (F n)
  rw [Fin.sum_univ_eq_sum_range]
  induction n with
  | zero => simp [step]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simp [step]

/-- Zero-dimensional differences are allowed and every final physical
degree of freedom is included. -/
theorem hprojBlock_resolution (mono : Monotone F) (top : F n = ⊤) :
    BlockResolution (hprojBlock F n) where
  hermitian := hprojBlock_hermitian F
  mul := hprojBlock_mul mono
  sum := by rw [hprojBlock_sum, top, hproj_top]

variable {T : Matrix (ι × ι) (ι × ι) ℂ}

/-- Forward growth alone excludes blocks too far above the source radius. -/
theorem hprojBlock_vanish (mono : Monotone F)
    (maps : ∀ r X, X ∈ F r → ∃ Y ∈ F (r + b), T *ᵥ X.vec = Y.vec)
    (i j : Fin (n + 1)) (far : j.val + b < i.val) :
    hprojBlock F n i * T * hprojBlock F n j = 0 := by
  have image := hproj_mul_of_maps (maps j.val)
  calc
    _ = hprojBlock F n i * (T * hproj (F j.val)) * hprojBlock F n j := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc T, hproj_mul_block mono,
        ite_eq_left (le_refl _)]
    _ = 0 := by
      rw [← image, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hprojBlock_mul_proj mono,
        ite_eq_right (not_le.mpr far), Matrix.zero_mul, Matrix.zero_mul, Matrix.zero_mul]

/-- A map and its adjoint increasing radii by at most `b` have bandwidth
at most `b` in every finite truncation of the filtration. -/
theorem hprojBlock_banded (mono : Monotone F) (n b : ℕ)
    (maps : ∀ r X, X ∈ F r → ∃ Y ∈ F (r + b), T *ᵥ X.vec = Y.vec)
    (adj : ∀ r X, X ∈ F r → ∃ Y ∈ F (r + b), T.conjTranspose *ᵥ X.vec = Y.vec) :
    Banded (hprojBlock F n) b T := by
  intro i j far
  by_cases high : j.val + b < i.val
  · exact hprojBlock_vanish mono maps i j high
  have low : i.val + b < j.val := by
    unfold Nat.dist at far
    omega
  have eq := congrArg Matrix.conjTranspose (hprojBlock_vanish mono adj j i low)
  simpa only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.conjTranspose_zero, (hprojBlock_hermitian _ _).eq, Matrix.mul_assoc] using eq

theorem hprojBlock_hsAd_banded (mono : Monotone F) (n b : ℕ) {D : Matrix ι ι ℂ}
    (maps : ∀ r X, X ∈ F r → D * X * D⁻¹ ∈ F (r + b))
    (adj : ∀ r X, X ∈ F r → Dᴴ * X * (Dᴴ)⁻¹ ∈ F (r + b)) :
    Banded (hprojBlock F n) b (hsAd D) := by
  refine hprojBlock_banded mono n b (fun r X h => ⟨_, maps r X h, hsAd_mulVec D X⟩) ?_
  rw [← hsAd_conjTranspose]
  exact fun r X h => ⟨_, adj r X h, hsAd_mulVec _ X⟩

theorem hprojBlock_hsAd_banded_of_hermitian (mono : Monotone F) (n b : ℕ)
    {D : Matrix ι ι ℂ} (hd : D.IsHermitian)
    (maps : ∀ r X, X ∈ F r → D * X * D⁻¹ ∈ F (r + b)) :
    Banded (hprojBlock F n) b (hsAd D) :=
  hprojBlock_hsAd_banded mono n b maps (by rw [hd.eq]; exact maps)

theorem hprojBlock_hsLie_banded_of_hermitian (mono : Monotone F) (n b : ℕ)
    {A : Matrix ι ι ℂ} (ha : A.IsHermitian)
    (maps : ∀ r X, X ∈ F r → ⁅A, X⁆ ∈ F (r + b)) :
    Banded (hprojBlock F n) b (hsLie A) := by
  have image : ∀ r X, X ∈ F r → ∃ Y ∈ F (r + b), hsLie A *ᵥ X.vec = Y.vec :=
    fun r X h => ⟨_, maps r X h, hsLie_mulVec A X⟩
  exact hprojBlock_banded mono n b image (by rw [(hsLie_hermitian ha).eq]; exact image)

end
end Lean4QIntegrability.MatrixPath
