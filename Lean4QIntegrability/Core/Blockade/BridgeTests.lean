module

public import Lean4QIntegrability.Core.Blockade.BridgeDifferences

/-! # Convergence of fixed-radius coordinates from local tests -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix MatrixPath Physical Filter Topology

variable {L r : ℕ} {α : Type*} {l : Filter α} {length : α → ℕ}

/-- Pair an arbitrary physical matrix against one fixed centered test.
The default value at insufficient lengths does not affect the limit. -/
def centeredTest (D : BridgeOperator (2 * r + 1)) (X : Phys .periodic L) : ℂ :=
  if h : r + 1 < L / 2 then normalizedTrace ((centeredBridgeEquiv h D).valᴴ * X) else 0

/-- Cumulative coordinates, extended by zero outside the interior regime. -/
def projectedData (r : ℕ) (X : Phys .periodic L) : BridgeOperator (2 * r + 1) :=
  if h : r + 1 < L / 2 then centeredCoordinates h X else 0

/-- Orthogonal difference coordinates, with the same extension. -/
def differenceData (r : ℕ) (X : Phys .periodic L) : BridgeOperator (2 * r + 1) :=
  if h : r + 1 < L / 2 then centeredDifferences r h X else 0

variable (grow : Tendsto length l atTop) (X : ∀ x, Phys .periodic (length x))
  (tests : ∀ D : BridgeOperator (2 * r + 1),
    ∃ z, Tendsto (fun x => centeredTest D (X x)) l (𝓝 z))

include grow tests

theorem tendsto_normalizedTrace_of_centeredTest :
    ∃ z, Tendsto (fun x => normalizedTrace (X x)) l (𝓝 z) := by
  obtain ⟨z, hz⟩ := tests 1
  refine ⟨z, hz.congr' ?_⟩
  filter_upwards [grow.eventually (eventually_ge_atTop (2 * r + 4))] with x hx
  rw [centeredTest, dite_eq_left (by omega), map_one]
  change normalizedTrace ((1 : Phys .periodic (length x))ᴴ * X x) = _
  rw [Matrix.conjTranspose_one, Matrix.one_mul]

/-- Test each matrix unit separately and divide by its strictly positive
limiting weight. Only the tests at this one radius are needed. -/
theorem tendsto_centeredCoordinates :
    ∃ D : BridgeOperator (2 * r + 1), ∀ a z u v,
      Tendsto (fun x => projectedData r (X x) a z u v) l (𝓝 (D a z u v)) := by
  choose limit lim using tests
  refine ⟨fun a z => Matrix.of fun u v =>
    limit (bridgeUnit a z u v) / (bridgeLimitWeight (2 * r + 1) a z : ℂ), ?_⟩
  intro a z u v
  have freq := ((tendsto_bridgeTraceWeight (2 * r + 1) a z).comp grow).ofReal
  have nz := Complex.ofReal_ne_zero.mpr (bridgeLimitWeight_pos (2 * r + 1) a z).ne'
  refine ((lim (bridgeUnit a z u v)).div freq nz).congr' ?_
  filter_upwards [grow.eventually (eventually_ge_atTop (2 * r + 4))] with x hx
  simp only [Pi.div_apply, Function.comp_apply, projectedData, centeredTest,
    dite_eq_left (by omega : r + 1 < length x / 2), centeredCoordinates_apply]

omit tests in
private theorem tests_previous
    (big : ∀ D : BridgeOperator (2 * (r + 1) + 1),
      ∃ z, Tendsto (fun x => centeredTest D (X x)) l (𝓝 z))
    (D : BridgeOperator (2 * r + 1)) :
    ∃ z, Tendsto (fun x => centeredTest D (X x)) l (𝓝 z) := by
  obtain ⟨z, hz⟩ := big (bridgeExtend D)
  refine ⟨z, hz.congr' ?_⟩
  filter_upwards [grow.eventually (eventually_ge_atTop (2 * r + 6))] with x hx
  rw [centeredTest, dite_eq_left (by omega), centeredBridgeEquiv_extend, centeredTest,
    dite_eq_left (by omega)]
  rfl

/-- Test convergence at one radius also yields its difference coordinates.
Enlarging a smaller test supplies the missing cumulative term. -/
theorem tendsto_centeredDifferences :
    ∃ D : BridgeOperator (2 * r + 1), ∀ a z u v,
      Tendsto (fun x => differenceData r (X x) a z u v) l (𝓝 (D a z u v)) := by
  obtain ⟨D, hd⟩ := tendsto_centeredCoordinates grow X tests
  cases r with
  | zero =>
    obtain ⟨w, hw⟩ := tendsto_normalizedTrace_of_centeredTest grow X tests
    refine ⟨D - w • 1, fun a z u v => ?_⟩
    have scaled := hw.mul_const ((1 : BridgeOperator 1) a z u v)
    refine ((hd a z u v).sub scaled).congr' ?_
    filter_upwards [grow.eventually (eventually_ge_atTop 4)] with x hx
    rw [differenceData, dite_eq_left (by omega), centeredDifferences,
      projectedData, dite_eq_left (by omega)]
    rfl
  | succ n =>
    obtain ⟨E, he⟩ := tendsto_centeredCoordinates (r := n) grow X
      (tests_previous grow X tests)
    refine ⟨D - bridgeExtend E, fun a z u v => ?_⟩
    have scaled := tendsto_bridgeDensity (d := fun x => projectedData n (X x)) he u.val v.val
    refine ((hd a z u v).sub scaled).congr' ?_
    filter_upwards [grow.eventually (eventually_ge_atTop (2 * n + 6))] with x hx
    simp only [differenceData, dite_eq_left (by omega : n + 1 + 1 < length x / 2),
      centeredDifferences, projectedData, dite_eq_left (by omega : n + 1 < length x / 2)]
    rfl

end
end Lean4QIntegrability.Blockade
