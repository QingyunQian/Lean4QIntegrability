module

public import Lean4QIntegrability.Core.Matrix.VectorPicard
import Lean4QIntegrability.Core.Matrix.Evolution
import Mathlib.Topology.Algebra.Order.Floor

/-! # Approximating the full evolution by a finite block integral iteration

First truncate the generator. Only the error of the truncated solution
uses a Picard iteration, so the truncation error has no large exponential
factor in the norm of the compressed generator. -/

namespace Lean4QIntegrability.MatrixPath

open Matrix Set Filter
open scoped Matrix.Norms.L2Operator Topology

variable {C a p B M R s : ℝ}

/-- Uniform error for a weight bound `M`, initial norm bound `R`, cutoff
`N` and iteration order `k`. -/
@[expose] public noncomputable def bandPicardError (B C a p M R : ℝ) (N k : ℕ) : ℝ :=
  B * bandTailBound C a p * Real.exp (-bandTailRate a p * N) * M +
    R * (((2 * (N : ℝ) + 1) ^ 2 * C) * B) ^ (k + 1) / (k + 1).factorial

/-- A tolerance first fixes a cutoff. Every sufficiently large iteration
order at each such cutoff then attains the tolerance. -/
public theorem eventually_bandPicardError_lt (B C M R : ℝ) (ha : 0 < a) (hp : 0 < p)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ᶠ k in atTop, bandPicardError B C a p M R N k < ε := by
  have tail : Tendsto (fun N : ℕ =>
      B * bandTailBound C a p * Real.exp (-bandTailRate a p * N) * M) atTop (𝓝 0) := by
    have e := Real.tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_natCast_atTop_atTop.const_mul_atTop (bandTailRate_pos ha hp))
    simpa only [Function.comp_def, neg_mul, mul_zero, zero_mul] using
      ((e.const_mul (B * bandTailBound C a p)).mul_const M)
  filter_upwards [tail.eventually_lt_const (half_pos hε)] with N hN
  let L := ((2 * (N : ℝ) + 1) ^ 2 * C) * B
  have step : Tendsto (fun k : ℕ => R * L ^ (k + 1) / (k + 1).factorial) atTop (𝓝 0) := by
    have h := (tendsto_add_atTop_iff_nat 1).mpr
      (FloorSemiring.tendsto_pow_div_factorial_atTop L)
    simpa only [← mul_div_assoc, mul_zero] using h.const_mul R
  filter_upwards [step.eventually_lt_const (half_pos hε)] with k hk
  exact (add_lt_add hN hk).trans_eq (add_halves ε)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {A : ℝ → Matrix ι ι ℂ} {x : ℝ → EuclideanSpace ℂ ι}
variable {n : ℕ} {P : Fin n → Matrix ι ι ℂ}

local notation (name := finitePicardAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ) (n := ι)

private theorem initial_flow (ha : ContinuousOn A (Icc 0 B)) (hB : 0 ≤ B)
    (v : EuclideanSpace ℂ ι) :
    ∃ y : ℝ → EuclideanSpace ℂ ι, y 0 = v ∧
      ∀ u ∈ Icc 0 B, HasDerivWithinAt y (T (A u) (y u)) (Icc 0 B) u := by
  obtain ⟨V, hV⟩ := exists_solves hB ha 1
  refine ⟨fun t => T (V t) v, ?_, ?_⟩
  · simp only [hV.1, map_one, one_apply_eq_self]
  intro u hu
  let e : Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι := LinearMap.toContinuousLinearMap
    { toFun := fun D => T D v
      map_add' := fun M N => by rw [map_add, _root_.add_apply]
      map_smul' := fun r M => by
        rw [RingHom.id_apply, ← Complex.coe_smul, map_smul, _root_.smul_apply, Complex.coe_smul] }
  have ap (D : Matrix ι ι ℂ) : e D = T D v := rfl
  have d := e.hasFDerivAt.comp_hasDerivWithinAt u (hV.2 u hu)
  simpa only [Function.comp_def, ap, map_mul, mul_apply_eq_comp] using d

/-- Compare the full solution to a finite integral iteration of the
truncated generator. Continuity is needed only for the compression.
The same cutoff and order work at every observation time. -/
public theorem BlockResolution.norm_sub_bandPicard_le (hP : BlockResolution P)
    (hC : 0 ≤ C) (ha : 0 < a) (hp : 0 < p) (N k : ℕ)
    (cont : ContinuousOn (fun u => bandTruncation P N (A u)) (Icc 0 B))
    (hx : ∀ u ∈ Icc 0 B, HasDerivWithinAt x (T (A u) (x u)) (Icc 0 B) u)
    (skew : ∀ u ∈ Icc 0 B, star (A u) = -A u)
    (bound : ∀ u ∈ Icc 0 B, ∀ i j, ‖P i * A u * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (weighted : ∀ u ∈ Icc 0 B, ‖T (bandWeight P p) (x u)‖ ≤ M)
    (radius : ‖x 0‖ ≤ R) (hs : s ∈ Icc 0 B) :
    ‖x s - picardVector (fun u => bandTruncation P N (A u)) (x 0) k s‖ ≤
      bandPicardError B C a p M R N k := by
  have hB := hs.1.trans hs.2
  have hM := (norm_nonneg _).trans (weighted s hs)
  have hD := bandTailBound_nonneg hC ha hp
  obtain ⟨y, hy0, hy⟩ := initial_flow cont hB (x 0)
  have tail := hP.norm_sub_bandTruncation_flow_le hC ha hp N hx hy hy0.symm skew
    bound weighted hs
  have step := norm_sub_picardVector_le_of_skew cont
    (M := (2 * (N : ℝ) + 1) ^ 2 * C) (by positivity)
    (fun u hu => hP.norm_bandTruncation_le hC ha (bound u hu) N)
    hy (fun u hu => hP.bandTruncation_skew N (skew u hu)) k hs
  rw [hy0] at step
  unfold bandPicardError
  have tri (z : EuclideanSpace ℂ ι) : ‖x s - z‖ ≤ ‖x s - y s‖ + ‖y s - z‖ := by
    simpa only [dist_eq_norm] using dist_triangle (x s) (y s) z
  refine (tri _).trans (add_le_add (tail.trans ?_) (step.trans ?_))
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hs.2 hD) (Real.exp_pos _).le) hM
  · exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right radius (by positivity))
      (by positivity)


omit [DecidableEq ι] in
/-- Compression preserves continuity on arbitrary time sets. -/
public theorem continuousOn_bandTruncation (P : Fin n → Matrix ι ι ℂ) (N : ℕ)
    {S : Set ℝ} (cont : ContinuousOn A S) :
    ContinuousOn (fun u => bandTruncation P N (A u)) S :=
  (continuousOn_const.mul cont).mul continuousOn_const

/-- Uniform approximation on the whole interval. Both thresholds can
be selected from the scalar error above, independently of the matrices. -/
public theorem BlockResolution.eventually_norm_sub_bandPicard_lt (hP : BlockResolution P)
    (hC : 0 ≤ C) (ha : 0 < a) (hp : 0 < p)
    (cont : ContinuousOn A (Icc 0 B))
    (hx : ∀ u ∈ Icc 0 B, HasDerivWithinAt x (T (A u) (x u)) (Icc 0 B) u)
    (skew : ∀ u ∈ Icc 0 B, star (A u) = -A u)
    (bound : ∀ u ∈ Icc 0 B, ∀ i j, ‖P i * A u * P j‖ ≤
      C * (1 + (i.val : ℝ) + j.val) * Real.exp (-a * Nat.dist i.val j.val))
    (weighted : ∀ u ∈ Icc 0 B, ‖T (bandWeight P p) (x u)‖ ≤ M)
    (radius : ‖x 0‖ ≤ R) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ N in atTop, ∀ᶠ k in atTop, ∀ s ∈ Icc 0 B,
      ‖x s - picardVector (fun u => bandTruncation P N (A u)) (x 0) k s‖ < ε := by
  filter_upwards [eventually_bandPicardError_lt B C M R ha hp hε] with N hN
  filter_upwards [hN] with k hk s hs
  exact (hP.norm_sub_bandPicard_le hC ha hp N k (continuousOn_bandTruncation P N cont)
    hx skew bound weighted radius hs).trans_lt hk

end Lean4QIntegrability.MatrixPath
