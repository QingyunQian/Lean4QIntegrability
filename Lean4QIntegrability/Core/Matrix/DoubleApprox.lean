module

public import Lean4QIntegrability.Core.Matrix.SignApprox
public import Lean4QIntegrability.Core.Quasilocal.DoubleSections

/-! # Resolvents on doubled common sections -/

@[expose] public section

namespace Lean4QIntegrability.MatrixPath
noncomputable section

open Filter Matrix
open scoped Matrix.Norms.L2Operator

variable {I : Type*} {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {l : Filter I} {S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))}
  {R : SectionRelation (fun i => EuclideanSpace ℂ (m i))}
  {U : ℕ → ∀ i, EuclideanSpace ℂ (m i) → Prop}
  {n : I → ℕ} {P : ∀ i, Fin (n i) → Matrix (m i) (m i) ℂ}
  {H : ∀ i, Matrix (m i) (m i) ℂ} {b : ℕ} {K u : ℝ}
  {x : ∀ i, EuclideanSpace ℂ (m i)}

local notation (name := doubleApproxAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- Doubling the fibers does not change the radius of a local lift. -/
theorem SectionBands.doubled (g : SectionBands l S R U P) :
    SectionBands l (doubleSections S) (doubleRelation R) (doubleLocal U)
      (fun i j => bothBlocks (P i j)) := by
  refine ⟨sectionTransfer_double g.transfer, hasLocalLifts_double g.lifts,
    g.resolution.mono (fun _ h => h.doubled), ?_, ?_⟩
  · intro y hy
    obtain ⟨r, hr⟩ := g.support (fun i => fstVec (y i)) hy.1
    obtain ⟨s, hs⟩ := g.support (fun i => sndVec (y i)) hy.2
    refine ⟨max r s, ?_⟩
    filter_upwards [hr, hs] with i hi hj j far
    rw [← pairVec_fstVec_sndVec (T (bothBlocks (P i j)) (y i))]
    simp only [bothBlocks, fstVec_fromBlocks_apply, sndVec_fromBlocks_apply,
      hi j ((le_max_left _ _).trans_lt far), hj j ((le_max_right _ _).trans_lt far),
      map_zero, _root_.zero_apply, add_zero]
    ext k
    cases k <;> rfl
  intro N hn
  filter_upwards [g.cutoff N hn] with i hi v
  rw [doubleLocal, bandCutoff_bothBlocks]
  simp only [bothBlocks, fstVec_fromBlocks_apply, sndVec_fromBlocks_apply,
    map_zero, _root_.zero_apply, add_zero, zero_add]
  exact ⟨hi _, hi _⟩

variable [l.NeBot]

theorem SectionBands.approximable_double_signR (g : SectionBands l S R U P)
    (pres : PreservesSections l R (fun i v => T (H i) v))
    (adj : PreservesSections l R (fun i v => T (star (H i)) v))
    (valid : ∀ᶠ i in l, BandSimilarity (P i) b (H i) K)
    (pos : 0 < u) {y : ∀ i, EuclideanSpace ℂ (m i ⊕ m i)}
    (hy : Approximable l (doubleSections S) y) :
    Approximable l (doubleSections S) (fun i => T (signR (double (H i)) u) (y i)) ∧
    Approximable l (doubleSections S) (fun i => T (star (signR (double (H i)) u)) (y i)) := by
  have d := preservesSections_double g.transfer H pres adj
  have v : ∀ᶠ i in l, (double (H i)).IsHermitian ∧
      BandSimilarity (fun j => bothBlocks (P i j)) b (double (H i)) K :=
    (valid.and g.resolution).mono fun i h => ⟨double_hermitian _, h.1.doubled h.2⟩
  exact ⟨g.doubled.approximable_signR d v pos hy,
    g.doubled.approximable_star_signR d v pos hy⟩

end
end Lean4QIntegrability.MatrixPath
