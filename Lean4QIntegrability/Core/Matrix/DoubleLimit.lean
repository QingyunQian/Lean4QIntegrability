module

public import Lean4QIntegrability.Core.Matrix.SignLimit
public import Lean4QIntegrability.Core.Matrix.DoubleApprox

/-! # Limits on a Hermitian dilation and its blocks -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Filter Matrix MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {I : Type*} {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {l : Filter I} {S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))}
  {R : SectionRelation (fun i => EuclideanSpace ℂ (m i))}
  {U : ℕ → ∀ i, EuclideanSpace ℂ (m i) → Prop}
  {n : I → ℕ} {P : ∀ i, Fin (n i) → Matrix (m i) (m i) ℂ}
  {Q : ℕ → ∀ i, EuclideanSpace ℂ (m i) →L[ℂ] EuclideanSpace ℂ (m i)}
  {H A B X : ∀ i, Matrix (m i) (m i) ℂ} {b : ℕ} {K u : ℝ}
  {x : ∀ i, EuclideanSpace ℂ (m i)}

local notation (name := doubleLimitEval) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- The inverse dilation is obtained by interchanging the two inverse
actions. All identities here are needed only on the eventual fibers. -/
private theorem preserves_inverse_double (tr : SectionTransfer l S R)
    (inv : PreservesSections l R (fun i v => T (A i)⁻¹ v))
    (iadj : PreservesSections l R (fun i v => T (star (A i)⁻¹) v))
    (valid : ∀ᶠ i in l, IsUnit (A i)) :
    PreservesSections l (doubleRelation R) (fun i v => T (double (A i))⁻¹ v) := by
  have k : PreservesSections l R (fun i v => T (star (star (A i)⁻¹)) v) := by
    simpa only [star_star] using inv
  have p := preservesSections_double tr (fun i => star (A i)⁻¹) iadj k
  have e : ∀ᶠ i in l, (double (A i))⁻¹ = double (star (A i)⁻¹) := by
    filter_upwards [valid] with i hi
    rw [double_inv hi, double, ← star_eq_conjTranspose, star_star,
      show star (A i)⁻¹ = (star (A i))⁻¹ from conjTranspose_nonsing_inv _]
  intro r
  obtain ⟨s, hs⟩ := p r
  refine ⟨s, ?_⟩
  filter_upwards [e, hs] with i ei hi
  filter_upwards [e, hi] with j ej hj v w hw
  rw [ei, ej]
  exact hj _ _ hw

theorem SectionBands.signSections_double [l.NeBot] [l.IsCountablyGenerated]
    (g : SectionBands l S R U P) (proj : LocalProjections l S Q) (pair : InnerLimits l S)
    (pres : PreservesSections l R (fun i v => T (A i) v))
    (adj : PreservesSections l R (fun i v => T (star (A i)) v))
    (inv : PreservesSections l R (fun i v => T (A i)⁻¹ v))
    (iadj : PreservesSections l R (fun i v => T (star (A i)⁻¹) v))
    (valid : ∀ᶠ i in l, BandSimilarity (P i) b (A i) K) :
    SignSections l (doubleSections S) (doubleRelation R) (doubleLocal U)
      (fun i j => bothBlocks (P i j)) (fun i => double (A i)) :=
  ⟨g.doubled, matrixIntegrals_double proj pair, preservesSections_double g.transfer A pres adj,
    preserves_inverse_double g.transfer inv iadj (valid.mono fun _ h => h.unit), b, K,
    (valid.and g.resolution).mono fun _ h => ⟨double_hermitian _, h.1.doubled h.2⟩⟩

theorem ApproxAction.diagonal (a : ApproxAction l S A) (b : ApproxAction l S B) :
    ApproxAction l (doubleSections S) (fun i => fromBlocks (A i) 0 0 (B i)) := by
  intro y hy
  obtain ⟨hi, hj⟩ := (approximable_double_iff l S _).mp hy
  rw [approximable_double_iff]
  simp only [fstVec_fromBlocks_apply, sndVec_fromBlocks_apply, map_zero, _root_.zero_apply,
    add_zero, zero_add]
  exact ⟨a _ hi, b _ hj⟩

theorem ApproxAction.upperRight {M : ∀ i, Matrix (m i ⊕ m i) (m i ⊕ m i) ℂ}
    (a : ApproxAction l (doubleSections S) M) :
    ApproxAction l S (fun i => (M i).toBlocks₁₂) := by
  intro y hy
  have ini := (approximable_double_iff l S (fun i => pairVec 0 (y i))).mpr
    ⟨Approximable.zero, hy⟩
  have r := ((approximable_double_iff l S _).mp (a _ ini)).1
  simpa only [fstVec_apply, fstVec_pairVec, sndVec_pairVec, map_zero, zero_add] using r

/-- Reading the lower-left component of the sign gives the adjoint
polar factor, including its action on norm limits of common sections. -/
theorem SignSections.star_polar [l.NeBot]
    (g : SignSections l (doubleSections S) (doubleRelation R) (doubleLocal U)
      (fun i j => bothBlocks (P i j)) (fun i => double (A i)))
    (unit : ∀ᶠ i in l, IsUnit (A i)) :
    ApproxAction l S (fun i => star (polar (A i))) := by
  refine ApproxAction.of_core (C := 3) (by norm_num) ?_ ?_
  · filter_upwards [unit] with i hi
    simpa using (PolarWeight.one hi).norm_star_polar_le hi
  intro y hy
  have ini : (fun i => pairVec (y i) 0) ∈ doubleSections S := ⟨hy, S.zero_mem⟩
  have r := ((approximable_double_iff _ _ _).mp (g.approximable_matrixSign ini)).2
  refine r.congr ?_
  filter_upwards [unit] with i hi
  rw [matrixSign_double hi, sndVec_double_apply, fstVec_pairVec]
  rfl

end
end Lean4QIntegrability.MatrixPath
