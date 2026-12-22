module

public import Lean4QIntegrability.Core.Matrix.ResolventTrial
public import Lean4QIntegrability.Core.Matrix.DoubleBands
public import Lean4QIntegrability.Core.Quasilocal.SectionSolve

/-! # Finite-section convergence on the imaginary axis -/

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

local notation (name := signApproxAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- The block resolutions are adapted to the common sections. A fixed
section has eventually bounded support, and each tapered vector can be
lifted at a radius fixed before choosing the underlying fiber. -/
structure SectionBands (l : Filter I) (S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i)))
    (R : SectionRelation (fun i => EuclideanSpace ℂ (m i)))
    (U : ℕ → ∀ i, EuclideanSpace ℂ (m i) → Prop)
    (P : ∀ i, Fin (n i) → Matrix (m i) (m i) ℂ) : Prop where
  transfer : SectionTransfer l S R
  lifts : HasLocalLifts l S R U
  resolution : ∀ᶠ i in l, BlockResolution (P i)
  support : ∀ y ∈ S, ∃ r : ℕ, ∀ᶠ i in l, ∀ j, r < j.val → T (P i j) (y i) = 0
  cutoff : ∀ N : ℕ, 0 < N → ∀ᶠ i in l, ∀ v, U N i (T (bandCutoff (P i) N) v)

variable [l.NeBot]

theorem SectionBands.bounded (g : SectionBands l S R U P) (hx : x ∈ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ i in l, ‖x i‖ ≤ C := by
  obtain ⟨s, hs⟩ := (g.transfer.mem_iff _).mp hx
  obtain ⟨i, hi, cmp⟩ := (hs.and (g.transfer.compare s)).exists
  refine ⟨2 * ‖x i‖ + 1, by positivity, ?_⟩
  filter_upwards [hi, cmp] with j hj q
  exact (q _ _ hj).trans (le_add_of_nonneg_right zero_le_one)

omit [l.NeBot] in
private theorem preserves_signFactor (tr : SectionTransfer l S R)
    (pres : PreservesSections l R (fun i v => T (H i) v)) (u : ℝ) :
    PreservesSections l R (fun i v => T (signFactor (H i) u) v) := by
  have a := (pres.smul ((1 - u : ℝ) : ℂ)).add
    (PreservesSections.id.smul ((u : ℂ) * Complex.I)) tr
  have e (i : I) : (1 - u) • H i = ((1 - u : ℝ) : ℂ) • H i := (Complex.coe_smul ..).symm
  simpa only [signFactor, e, map_add, map_smul, _root_.add_apply, _root_.smul_apply,
    map_one, one_apply_eq_self] using a

/-- The inverses at a fixed nonzero imaginary shift respect norm
approximation even when the unshifted matrices have no common norm bound
and the dimensions of the fibers tend to infinity. -/
theorem SectionBands.approximable_signR (g : SectionBands l S R U P)
    (pres : PreservesSections l R (fun i v => T (H i) v))
    (valid : ∀ᶠ i in l, (H i).IsHermitian ∧ BandSimilarity (P i) b (H i) K)
    (pos : 0 < u) (hx : Approximable l S x) :
    Approximable l S (fun i => T (signR (H i) u) (x i)) := by
  have c : 0 < 2 / u := by positivity
  refine hx.map (fun i v => T (signR (H i) u) v) c ?_ ?_
  · filter_upwards [valid] with i hi v w
    rw [← map_sub]
    have a := (T (signR (H i) u)).le_opNorm (v - w)
    rw [l2_opNorm_toEuclideanCLM] at a
    exact a.trans (mul_le_mul_of_nonneg_right (norm_signR_le hi.1 hi.2.unit pos) (norm_nonneg _))
  intro y hy
  refine g.transfer.solve g.lifts (preserves_signFactor g.transfer pres u) hy c ?_ ?_
  · filter_upwards [valid] with i hi
    exact norm_signR_sub_le hi.1 hi.2.unit pos _
  intro ε he
  obtain ⟨r, hr⟩ := g.support y hy
  obtain ⟨C, hc, bound⟩ := g.bounded hy
  have hk := valid.exists.choose_spec.2.nonneg
  let A := (2 * (b : ℝ) + 1) ^ 2 * K * b
  have ha : 0 ≤ A := by unfold A; positivity
  obtain ⟨N, hn⟩ := exists_nat_gt ((A + r) * C / ε)
  have ne : 0 < (N : ℝ) := lt_of_le_of_lt (by positivity) hn
  have hp : 0 < N := by exact_mod_cast ne
  refine ⟨N, ?_⟩
  filter_upwards [g.resolution, valid, g.cutoff N hp, hr, bound] with i hP hi low supp bd
  refine ⟨_, low (T (signR (H i) u) (y i)), ?_⟩
  apply (norm_signFactor_cutoff_residual hP hi.1 hi.2 u hp _ supp).trans_lt
  calc
    _ ≤ (A / N + (r : ℝ) / N) * C := mul_le_mul_of_nonneg_left bd (by positivity)
    _ = (A + r) * C / N := by rw [← add_div, div_mul_eq_mul_div]
    _ < ε := (div_lt_iff₀ ne).mpr (by rw [mul_comm ε]; exact (div_lt_iff₀ he).mp hn)

theorem SectionBands.approximable_star_signR (g : SectionBands l S R U P)
    (pres : PreservesSections l R (fun i v => T (H i) v))
    (valid : ∀ᶠ i in l, (H i).IsHermitian ∧ BandSimilarity (P i) b (H i) K)
    (pos : 0 < u) (hx : Approximable l S x) :
    Approximable l S (fun i => T (star (signR (H i) u)) (x i)) := by
  have pr : PreservesSections l R (fun i v => T (-H i) v) := by
    simpa only [map_neg, _root_.neg_apply, neg_one_smul] using pres.smul (-1)
  have va : ∀ᶠ i in l, (-H i).IsHermitian ∧ BandSimilarity (P i) b (-H i) K :=
    valid.mono fun _ h => ⟨h.1.neg, h.2.neg⟩
  refine ((g.approximable_signR pr va pos hx).smul (-1)).congr ?_
  filter_upwards [valid] with i hi
  simp only [Pi.smul_apply, neg_one_smul, signR_neg hi.1 hi.2.unit, map_neg,
    _root_.neg_apply, neg_neg]

end
end Lean4QIntegrability.MatrixPath
