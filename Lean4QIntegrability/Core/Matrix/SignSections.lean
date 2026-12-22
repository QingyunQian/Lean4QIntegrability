module

public import Lean4QIntegrability.Core.Matrix.ApproxAction
public import Lean4QIntegrability.Core.Matrix.DoubleIntegral
public import Lean4QIntegrability.Core.Matrix.SignApprox

/-! # Resolvent products of a common Hermitian family -/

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
  {H A B X : ∀ i, Matrix (m i) (m i) ℂ} {b : ℕ} {K u : ℝ}
  {x : ∀ i, EuclideanSpace ℂ (m i)}

local notation (name := signSectionsEval) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- Hypotheses on one invertible Hermitian family. The matrices and
their inverses are allowed to be unbounded in operator norm. -/
structure SignSections (l : Filter I) (S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i)))
    (R : SectionRelation (fun i => EuclideanSpace ℂ (m i)))
    (U : ℕ → ∀ i, EuclideanSpace ℂ (m i) → Prop)
    (P : ∀ i, Fin (n i) → Matrix (m i) (m i) ℂ)
    (H : ∀ i, Matrix (m i) (m i) ℂ) : Prop where
  bands : SectionBands l S R U P
  integral : MatrixIntegrals l S
  pres : PreservesSections l R (fun i v => T (H i) v)
  inv : PreservesSections l R (fun i v => T (H i)⁻¹ v)
  valid : ∃ (b : ℕ) (K : ℝ), ∀ᶠ i in l,
    (H i).IsHermitian ∧ BandSimilarity (P i) b (H i) K

namespace SignSections

theorem regular (g : SignSections l S R U P H) :
    ∀ᶠ i in l, (H i).IsHermitian ∧ IsUnit (H i) := by
  obtain ⟨_, _, h⟩ := g.valid
  exact h.mono fun _ hi => ⟨hi.1, hi.2.unit⟩

variable [l.NeBot]

theorem graph_bound (g : SignSections l S R U P H) (hx : x ∈ S) :
    ∃ D : ℝ, ∀ᶠ i in l, ‖T (H i) (x i)‖ ≤ D ∧ ‖T (H i)⁻¹ (x i)‖ ≤ D := by
  obtain ⟨C, _, hc⟩ := g.bands.bounded (g.pres.mem g.bands.transfer hx)
  obtain ⟨D, _, hd⟩ := g.bands.bounded (g.inv.mem g.bands.transfer hx)
  refine ⟨max C D, ?_⟩
  filter_upwards [hc, hd] with i hi hj
  exact ⟨hi.trans (le_max_left _ _), hj.trans (le_max_right _ _)⟩

theorem resolvents (g : SignSections l S R U P H) (pos : 0 < u) :
    ApproxAction l S (fun i => signR (H i) u) ∧
    ApproxAction l S (fun i => star (signR (H i) u)) := by
  obtain ⟨_, _, h⟩ := g.valid
  exact ⟨fun _ hx => g.bands.approximable_signR g.pres h pos hx,
    fun _ hx => g.bands.approximable_star_signR g.pres h pos hx⟩

theorem sign_integrand (g : SignSections l S R U P H) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ApproxAction l S (fun i => H i * (signDenom (H i) u)⁻¹) := by
  obtain ⟨a, b⟩ := g.resolvents hu.1
  have side := g.regular.mono fun _ h => signSide_signR h.1 h.2 u
  refine ((a.mul_left g.bands.transfer g.pres side hu.2).mul b).congr ?_
  filter_upwards [g.regular] with i hi
  rw [← (signSide_signR hi.1 hi.2 u).comm.eq, Matrix.mul_assoc, signR_mul_star hi.1]

theorem variation (g : SignSections l S R U P H)
    (rel : ApproxAction l S (fun i => (H i)⁻¹ * X i)) (hu : u ∈ Ioo (0 : ℝ) 1) :
    ApproxAction l S (fun i => signVariation (H i) (H i) (X i) u) := by
  obtain ⟨a, b⟩ := g.resolvents hu.1
  have side := g.regular.mono fun _ h => signSide_signR h.1 h.2 u
  have adj := g.regular.mono fun _ h => (signSide_signR h.1 h.2 u).adjoint h.1
  have unit := g.regular.mono fun _ h => h.2
  have c := a.pair a g.bands.transfer g.pres side hu.2 unit rel
  have d := b.pair b g.bands.transfer g.pres adj hu.2 unit rel
  exact (c.add d).smul (-(1 / 2))

end SignSections

end
end Lean4QIntegrability.MatrixPath
