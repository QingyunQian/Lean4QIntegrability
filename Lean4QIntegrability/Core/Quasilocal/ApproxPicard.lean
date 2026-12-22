module

public import Lean4QIntegrability.Core.Quasilocal.ApproxIntegral
public import Lean4QIntegrability.Core.Matrix.VectorPicard

/-! # Finite integral iterations in varying spaces

For each fixed order the iterates admit a common eventual bound, even
when the dimension varies. This lets us integrate the approximations
at individual times without a uniform continuity requirement. -/

namespace Lean4QIntegrability.LocalProjections

open Filter MatrixPath MeasureTheory Set
open scoped Matrix.Norms.L2Operator

variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated] [l.NeBot]
  {B K s : ℝ}

section Interval

variable {E : I → Type*} [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℂ (E i)]
  [∀ i, CompleteSpace (E i)] {S : Submodule ℂ (∀ i, E i)}
  {Q : ℕ → ∀ i, E i →L[ℂ] E i} {f : ∀ i, ℝ → E i}

/-- Integrate continuous sections bounded uniformly on an interval.
Both continuity and domination need only hold eventually. -/
public theorem approximable_intervalIntegral (hq : LocalProjections l S Q)
    (pair : InnerLimits l S)
    (cont : ∀ᶠ i in l, ContinuousOn (f i) (Icc 0 B))
    (bound : ∀ᶠ i in l, ∀ t ∈ Icc 0 B, ‖f i t‖ ≤ K)
    (app : ∀ t ∈ Icc 0 B, Approximable l S (fun i => f i t))
    (hs : s ∈ Icc 0 B) : Approximable l S (fun i => ∫ t in (0 : ℝ)..s, f i t) := by
  simp only [intervalIntegral.integral_of_le hs.1]
  have incl := Icc_subset_Icc (le_refl (0 : ℝ)) hs.2
  have hg : IntegrableOn (fun _ => K) (Ioc 0 s) volume :=
    integrableOn_const measure_Ioc_lt_top.ne
  refine hq.integral (f := f) pair ?_ hg ?_ ?_
  · exact cont.mono fun i hi => ((hi.mono incl).intervalIntegrable_of_Icc hs.1).1
  · filter_upwards [bound] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    exact hi t (incl (Ioc_subset_Icc_self ht))
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  exact app t (incl (Ioc_subset_Icc_self ht))

end Interval

variable {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))}
  {Q : ℕ → ∀ i, EuclideanSpace ℂ (m i) →L[ℂ] EuclideanSpace ℂ (m i)}
  {A : ∀ i, ℝ → Matrix (m i) (m i) ℂ}
  {v : ∀ i, EuclideanSpace ℂ (m i)}

local notation (name := approxPicardAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

private theorem step_continuousOn {i : I} (hA : ContinuousOn (A i) (Icc 0 B))
    (hB : 0 ≤ B) (v : EuclideanSpace ℂ (m i)) (k : ℕ) :
    ContinuousOn (fun t => T (A i t) (picardVector (A i) v k t)) (Icc 0 B) := by
  have h : Continuous (fun M : Matrix (m i) (m i) ℂ => T M) :=
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := m i)).toAlgEquiv.toLinearEquiv.toLinearMap
      |>.continuous_of_finiteDimensional
  exact (h.comp_continuousOn hA).clm_apply (continuousOn_picardVector hA hB v k)

/-- A bounded family of continuous generators that preserves
approximability at each fixed time also preserves it under each
finite Picard iteration. The bound may depend on the iteration order. -/
public theorem approximable_picardVector (hq : LocalProjections l S Q)
    (pair : InnerLimits l S) (init : Approximable l S v)
    (cont : ∀ᶠ i in l, ContinuousOn (A i) (Icc 0 B))
    (hK : 0 ≤ K) (bound : ∀ᶠ i in l, ∀ t ∈ Icc 0 B, ‖A i t‖ ≤ K)
    (action : ∀ t ∈ Icc 0 B, ∀ y, Approximable l S y →
      Approximable l S (fun i => T (A i t) (y i)))
    (k : ℕ) (hs : s ∈ Icc 0 B) :
    Approximable l S (fun i => picardVector (A i) (v i) k s) := by
  have hB := hs.1.trans hs.2
  obtain ⟨R, hR, vr⟩ := init.bounded pair.bounded
  suffices (∀ u ∈ Icc 0 B, Approximable l S (fun i => picardVector (A i) (v i) k u)) ∧
      ∃ D : ℝ, 0 ≤ D ∧ ∀ᶠ i in l, ∀ u ∈ Icc 0 B, ‖picardVector (A i) (v i) k u‖ ≤ D from
    this.1 s hs
  induction k with
  | zero =>
    exact ⟨fun _ _ => init, R, hR.le, vr.mono (fun i hi _ _ => hi)⟩
  | succ k ih =>
    obtain ⟨app, D, hD, cap⟩ := ih
    let f (i : I) (t : ℝ) := T (A i t) (picardVector (A i) (v i) k t)
    have fb : ∀ᶠ i in l, ∀ t ∈ Icc 0 B, ‖f i t‖ ≤ K * D := by
      filter_upwards [bound, cap] with i hi ci t ht
      refine ((T (A i t)).le_of_opNorm_le ?_ _).trans
        (mul_le_mul_of_nonneg_left (ci t ht) hK)
      rw [Matrix.l2_opNorm_toEuclideanCLM]
      exact hi t ht
    constructor
    · intro u hu
      have fc : ∀ᶠ i in l, ContinuousOn (f i) (Icc 0 B) :=
        cont.mono fun i hi => step_continuousOn (A := A) hi hB (v i) k
      exact init.add (hq.approximable_intervalIntegral pair fc fb
        (fun t ht => action t ht _ (app t ht)) hu)
    refine ⟨R + K * D * B, by positivity, ?_⟩
    filter_upwards [vr, fb] with i ri fi u hu
    have bd : ∀ t ∈ uIoc 0 u, ‖f i t‖ ≤ K * D := by
      rw [uIoc_of_le hu.1]
      exact fun t ht => fi t (Icc_subset_Icc le_rfl hu.2 (Ioc_subset_Icc_self ht))
    have h := intervalIntegral.norm_integral_le_of_norm_le_const bd
    rw [sub_zero, abs_of_nonneg hu.1] at h
    exact (norm_add_le _ _).trans (add_le_add ri
      (h.trans (mul_le_mul_of_nonneg_left hu.2 (mul_nonneg hK hD))))

end Lean4QIntegrability.LocalProjections
