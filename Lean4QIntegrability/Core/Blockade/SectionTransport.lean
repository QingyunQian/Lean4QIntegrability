module

public import Lean4QIntegrability.Core.Blockade.SplitLocality
public import Lean4QIntegrability.Core.Blockade.SectionProjection
public import Lean4QIntegrability.Core.Quasilocal.ApproxFlow

/-! # Limits of the forward Hilbert–Schmidt transport on even rings

First evolve common test sections, whose centered block support is
eventually bounded. Contraction then extends the evolution to every
approximable section. Moving the forward transport to the test vector
gives scalar limits for the adjoint evolution. -/

namespace Lean4QIntegrability.Blockade

open Filter Matrix MatrixPath Set
open scoped Matrix.Norms.L2Operator InnerProductSpace

local notation (name := sectionTransportAction) "T" => Matrix.toEuclideanCLM (𝕜 := ℂ)

variable {t : ℝ} {x y : ∀ L, HSFiber L}

/-- The compressed generator at every fixed time preserves approximation
by common sections. No common site cutoff for different times is required. -/
@[expose] public def SplitGeneratorPreserves (B : ℝ) : Prop :=
  ∀ N u, u ∈ Icc 0 B → ∀ {x : ∀ L, HSFiber L}, Approximable evenLengths bridgeSections x →
    Approximable evenLengths bridgeSections (fun L =>
      T (bandTruncation (centeredBridgeBlocks L) N
        (generator (splitUnitary (hsLie (evenFlips L)) (hsLie (oddFlips L))) u)) (x L))

section Vector

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
  {A V : ℝ → Matrix ι ι ℂ}

private theorem vector_deriv (hV : Solves A 0 t 1 V) (x : EuclideanSpace ℂ ι)
    (u : ℝ) (hu : u ∈ Icc 0 t) :
    HasDerivWithinAt (fun v => T (V v) x) (T (A u) (T (V u) x)) (Icc 0 t) u := by
  let e : Matrix ι ι ℂ →L[ℝ] EuclideanSpace ℂ ι := LinearMap.toContinuousLinearMap
    { toFun := fun M => T M x
      map_add' := fun M N => by rw [map_add, _root_.add_apply]
      map_smul' := fun r M => by
        rw [RingHom.id_apply, ← Complex.coe_smul, map_smul, _root_.smul_apply, Complex.coe_smul] }
  have ap (M : Matrix ι ι ℂ) : e M = T M x := rfl
  have d := e.hasFDerivAt.comp_hasDerivWithinAt u (hV.2 u hu)
  simpa only [Function.comp_def, ap, map_mul, mul_apply_eq_comp] using d

private theorem split_contraction (X Y : Matrix ι ι ℂ) (ht : 0 ≤ t)
    (v w : EuclideanSpace ℂ ι) :
    ‖T (splitTransport X Y t ht) v - T (splitTransport X Y t ht) w‖ ≤ 1 * ‖v - w‖ := by
  rw [← map_sub, one_mul]
  have sol := transport_solves (contDiff_splitUnitary X Y) (splitUnitary_mem X Y) ht
  have h := norm_flow_le_of_skew (vector_deriv sol (v - w))
    (fun u _ => generator_skew (contDiff_splitUnitary X Y) (splitUnitary_mem X Y) u)
    (right_mem_Icc.mpr ht)
  simpa only [splitTransport, sol.1, map_one, one_apply_eq_self] using h

end Vector

private theorem bridgeSection_weight {p : ℝ} (hp : 0 ≤ p) (hx : x ∈ bridgeSections) :
    ∃ M : ℝ, ∀ᶠ L in evenLengths, ‖T (bandWeight (centeredBridgeBlocks L) p) (x L)‖ ≤ M := by
  obtain ⟨R, bound⟩ := innerLimits_bridgeSections.bounded _ hx
  obtain ⟨r, D, support⟩ := mem_bridgeSections.mp hx
  refine ⟨Real.exp (p * (r + 1 : ℕ)) * R, ?_⟩
  filter_upwards [bound, support] with L le h
  obtain ⟨room, eq⟩ := h
  refine le_trans ?_ (mul_le_mul_of_nonneg_left le (Real.exp_pos _).le)
  have small := (centeredBridgeBlocks_resolution L).norm_bandWeight_apply_le hp
    (centeredBridgeBlocks_vanish (centeredBridgeEquiv room D).property)
  rw [eq, hsVector, ← Complex.coe_smul, map_smul, norm_smul, norm_smul,
    Matrix.toEuclideanCLM_toLp, mul_left_comm]
  exact mul_le_mul_of_nonneg_left small (norm_nonneg _)

private theorem transport_of_mem (ht : 0 ≤ t) (action : SplitGeneratorPreserves t)
    (hx : x ∈ bridgeSections) :
    Approximable evenLengths bridgeSections (fun L =>
      T (splitTransport (hsLie (evenFlips L)) (hsLie (oddFlips L)) t ht) (x L)) := by
  let X := fun L => hsLie (evenFlips L)
  let Y := fun L => hsLie (oddFlips L)
  let U := fun L => splitUnitary (X L) (Y L)
  let A := fun L => generator (U L)
  let V := fun L => transport (U L) (contDiff_splitUnitary _ _) (splitUnitary_mem _ _) ht
  let z := fun L s => T (V L s) (x L)
  have sol (L : ℕ) : Solves (A L) 0 t 1 (V L) :=
    transport_solves (contDiff_splitUnitary (X L) (Y L)) (splitUnitary_mem _ _) ht
  have z0 (L : ℕ) : z L 0 = x L := by
    unfold z
    rw [(sol L).1, map_one]
    rfl
  have init : Approximable evenLengths bridgeSections (fun L => z L 0) :=
    (Approximable.of_mem hx).congr (Eventually.of_forall fun L => (z0 L).symm)
  obtain ⟨C, a, hC, ha, decay⟩ := exists_split_generator_decay t
  have half := half_pos ha
  have hp := mul_pos half (Real.exp_pos (-bandFlowRate C a * t))
  obtain ⟨R, radius⟩ := innerLimits_bridgeSections.bounded _ hx
  obtain ⟨M, weight⟩ := bridgeSection_weight half.le hx
  refine localProjections_bridge.approximable_flow
    (P := centeredBridgeBlocks) (A := A) (x := z) (M := Real.exp (bandFlowRate C a * t) * M)
    (R := R) innerLimits_bridgeSections hC ha hp init
    (fun N u hu _ h => action N u hu h) ?_ (right_mem_Icc.mpr ht)
  filter_upwards [eventually_evenLengths, radius, weight] with L even bounded weighted
  have hP := centeredBridgeBlocks_resolution L
  have skew (u : ℝ) (_ : u ∈ Icc 0 t) : star (A L u) = -A L u :=
    generator_skew (contDiff_splitUnitary (X L) (Y L)) (splitUnitary_mem _ _) u
  have bound (u : ℝ) (hu : u ∈ Icc 0 t) := decay even
    (show |u| ≤ t by rw [abs_of_nonneg hu.1]; exact hu.2)
  refine ⟨hP, (continuous_generator (contDiff_splitUnitary (X L) (Y L))).continuousOn,
    vector_deriv (sol L) (x L), skew, bound, ?_, by rwa [z0]⟩
  intro u hu
  exact (hP.norm_bandWeight_solves_le hC ha half.le le_rfl (sol L) skew bound hu (x L)).trans
    (mul_le_mul_of_nonneg_left weighted (Real.exp_pos _).le)

/-- Forward Hilbert–Schmidt transport preserves approximation by common
sections. This includes all the common test sections themselves. -/
public theorem approximable_hsSplitTransport (ht : 0 ≤ t) (action : SplitGeneratorPreserves t)
    (hx : Approximable evenLengths bridgeSections x) :
    Approximable evenLengths bridgeSections (fun L =>
      T (splitTransport (hsLie (evenFlips L)) (hsLie (oddFlips L)) t ht) (x L)) := by
  exact hx.map (fun L => T (splitTransport (hsLie (evenFlips L)) (hsLie (oddFlips L)) t ht))
    zero_lt_one (Eventually.of_forall fun L => split_contraction _ _ ht)
    (fun _ h => transport_of_mem ht action h)

/-- The adjoint transport can instead be applied to the test vector
as the forward transport. -/
public theorem inner_star_hsSplitTransport (ht : 0 ≤ t) (L : ℕ) (v w : HSFiber L) :
    let V := splitTransport (hsLie (evenFlips L)) (hsLie (oddFlips L)) t ht
    ⟪v, T (star V) w⟫_ℂ = ⟪T V v, w⟫_ℂ := by
  dsimp only
  rw [map_star, ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]

/-- Scalar tests of the backward evolution have limits. -/
public theorem pairingLimits_star_hsSplitTransport (ht : 0 ≤ t) (action : SplitGeneratorPreserves t)
    (hy : Approximable evenLengths bridgeSections y) :
    PairingLimits evenLengths bridgeSections (fun L =>
      T (star (splitTransport (hsLie (evenFlips L)) (hsLie (oddFlips L)) t ht)) (y L)) := by
  intro v hv
  obtain ⟨z, h⟩ := innerLimits_bridgeSections.tendsto_inner
    (approximable_hsSplitTransport ht action (Approximable.of_mem hv)) hy
  exact ⟨z, h.congr' (Eventually.of_forall fun L =>
    (inner_star_hsSplitTransport ht L (v L) (y L)).symm)⟩

end Lean4QIntegrability.Blockade
