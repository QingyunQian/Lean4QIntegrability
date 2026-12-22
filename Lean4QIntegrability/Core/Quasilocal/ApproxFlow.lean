module

public import Lean4QIntegrability.Core.Quasilocal.ApproxPicard
public import Lean4QIntegrability.Core.Matrix.BandPicard

/-! # From finite-block limits to the full vector evolution

The projections used to integrate sections need not be the spectral
blocks used to truncate the generator. The cutoff and iteration order
are both chosen before the ambient space. -/

namespace Lean4QIntegrability.LocalProjections

open Filter MatrixPath Set
open scoped Matrix.Norms.L2Operator

variable {I : Type*} {l : Filter I} [l.IsCountablyGenerated] [l.NeBot]
  {B C a p M R s : ℝ}
  {m : I → Type*} [∀ i, Fintype (m i)] [∀ i, DecidableEq (m i)]
  {S : Submodule ℂ (∀ i, EuclideanSpace ℂ (m i))}
  {Q : ℕ → ∀ i, EuclideanSpace ℂ (m i) →L[ℂ] EuclideanSpace ℂ (m i)}
  {n : I → ℕ} {P : ∀ i, Fin (n i) → Matrix (m i) (m i) ℂ}
  {A : ∀ i, ℝ → Matrix (m i) (m i) ℂ}
  {x : ∀ i, ℝ → EuclideanSpace ℂ (m i)}

local notation (name := approxFlowAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

/-- Approximability propagates from the initial section to every time
of the evolution. For each fixed radius only the action of the compressed
generator at each fixed time has to preserve approximability. -/
public theorem approximable_flow (hq : LocalProjections l S Q) (pair : InnerLimits l S)
    (hC : 0 ≤ C) (ha : 0 < a) (hp : 0 < p)
    (init : Approximable l S (fun i => x i 0))
    (action : ∀ N t, t ∈ Icc 0 B → ∀ y, Approximable l S y →
      Approximable l S (fun i => T (bandTruncation (P i) N (A i t)) (y i)))
    (valid : ∀ᶠ i in l, BlockResolution (P i) ∧ ContinuousOn (A i) (Icc 0 B) ∧
      (∀ u ∈ Icc 0 B, HasDerivWithinAt (x i) (T (A i u) (x i u)) (Icc 0 B) u) ∧
      (∀ u ∈ Icc 0 B, star (A i u) = -A i u) ∧
      (∀ u ∈ Icc 0 B, ∀ j k, ‖P i j * A i u * P i k‖ ≤
        C * (1 + (j.val : ℝ) + k.val) * Real.exp (-a * Nat.dist j.val k.val)) ∧
      (∀ u ∈ Icc 0 B, ‖T (bandWeight (P i) p) (x i u)‖ ≤ M) ∧ ‖x i 0‖ ≤ R)
    (hs : s ∈ Icc 0 B) : Approximable l S (fun i => x i s) := by
  apply Approximable.of_approx
  intro ε pos
  obtain ⟨N, hN⟩ := (eventually_bandPicardError_lt B C M R ha hp pos).exists
  obtain ⟨k, hk⟩ := hN.exists
  let D (i : I) (u : ℝ) := bandTruncation (P i) N (A i u)
  refine ⟨fun i => picardVector (D i) (x i 0) k s, ?_, ?_⟩
  · refine hq.approximable_picardVector (A := D) pair init ?_
      (K := (2 * (N : ℝ) + 1) ^ 2 * C) (by positivity) ?_ (action N) k hs
    · exact valid.mono fun i hi => continuousOn_bandTruncation (P i) N hi.2.1
    filter_upwards [valid] with i hi t ht
    obtain ⟨hP, _, _, _, bound, _⟩ := hi
    exact hP.norm_bandTruncation_le hC ha (bound t ht) N
  filter_upwards [valid] with i hi
  obtain ⟨hP, cont, hx, skew, bound, weighted, radius⟩ := hi
  exact (hP.norm_sub_bandPicard_le hC ha hp N k (continuousOn_bandTruncation (P i) N cont)
    hx skew bound weighted radius hs).trans_lt hk

end Lean4QIntegrability.LocalProjections
