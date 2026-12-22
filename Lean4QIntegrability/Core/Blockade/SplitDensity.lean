module

public import Lean4QIntegrability.Core.Blockade.CenteredTests
public import Lean4QIntegrability.Core.Blockade.SplitEnergyLimit

/-! # Transporting local densities with a positive exponential weight -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Matrix MatrixPath Blockade Filter
open scoped Matrix.Norms.L2Operator

namespace Blockade

/-- Pull a physical observable back by the split transport. -/
def splitPullback {L : ℕ} (t : ℝ) (ht : 0 ≤ t) (X : Phys .periodic L) : Phys .periodic L :=
  let V := splitTransport (evenFlips L) (oddFlips L) t ht
  star V * X * V

/-- The approximants and the bounds are taken on all sufficiently
long even rings. The two conditions are independent of the transport. -/
structure SplitLocalDensity (D : ∀ L, Phys .periodic L) : Prop where
  approx : Approximable evenLengths bridgeSections (fun L => hsVector (D L))
  weight : ∃ p K : ℝ, 0 < p ∧ 0 < K ∧ ∀ᶠ L in evenLengths,
    ‖WithLp.toLp 2 (bandWeight (centeredBridgeBlocks L) p *ᵥ (D L).vec)‖ ≤
      Real.sqrt (Fintype.card (Basis .periodic L)) * K

variable {t : ℝ} {D E : ∀ L, Phys .periodic L}

theorem hsVector_splitPullback (ht : 0 ≤ t) {L : ℕ} (X : Phys .periodic L) :
    hsVector (splitPullback t ht X) =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (star (splitTransport (hsLie (evenFlips L)) (hsLie (oddFlips L)) t ht))
        (hsVector X) := by
  let V := splitTransport (evenFlips L) (oddFlips L) t ht
  have hV : V ∈ unitaryGroup _ ℂ := splitTransport_mem _ _ _ ht
  rw [← hsAd_splitTransport, star_eq_conjTranspose, ← hsAd_conjTranspose, hsAd_hsVector]
  change hsVector (star V * X * V) = hsVector (star V * X * (star V)⁻¹)
  rw [Matrix.inv_eq_right_inv (mem_unitaryGroup_iff'.mp hV)]

private theorem lower_weight {L : ℕ} {p q : ℝ} (le : p ≤ q) (X : Phys .periodic L) :
    ‖WithLp.toLp 2 (bandWeight (centeredBridgeBlocks L) p *ᵥ X.vec)‖ ≤
      ‖WithLp.toLp 2 (bandWeight (centeredBridgeBlocks L) q *ᵥ X.vec)‖ := by
  simpa only [Matrix.toEuclideanCLM_toLp] using
    (centeredBridgeBlocks_resolution L).bandWeight_apply_mono (WithLp.toLp 2 X.vec) le

theorem SplitLocalDensity.half_add (d : SplitLocalDensity D) (e : SplitLocalDensity E) :
    SplitLocalDensity (fun L => (1 / 2 : ℝ) • (D L + E L)) := by
  constructor
  · refine ((d.approx.add e.approx).smul ((1 / 2 : ℝ) : ℂ)).congr ?_
    filter_upwards with L
    rw [Pi.smul_apply, Pi.add_apply, ← hsVector_add, ← hsVector_smul, Complex.coe_smul]
  obtain ⟨p, K, hp, hk, hd⟩ := d.weight
  obtain ⟨q, C, hq, hc, he⟩ := e.weight
  refine ⟨min p q, (K + C) / 2, lt_min hp hq, by positivity, ?_⟩
  filter_upwards [hd, he] with L hD hE
  have a := (lower_weight (min_le_left p q) (D L)).trans hD
  have b := (lower_weight (min_le_right p q) (E L)).trans hE
  rw [vec_smul, vec_add, Matrix.mulVec_smul, Matrix.mulVec_add, WithLp.toLp_smul,
    WithLp.toLp_add, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  linarith

theorem SplitLocalDensity.pairingLimits (d : SplitLocalDensity D) (ht : 0 ≤ t) :
    PairingLimits evenLengths bridgeSections (fun L => hsVector (splitPullback t ht (D L))) := by
  simp only [hsVector_splitPullback]
  exact pairingLimits_star_hsSplitTransport ht (splitGeneratorPreserves t) d.approx

/-- The last, unrestricted block satisfies the same exponential estimate
as all the interior difference projections. -/
theorem SplitLocalDensity.decay (d : SplitLocalDensity D) (ht : 0 ≤ t) :
    ∃ K ρ : ℝ, 0 < K ∧ 0 < ρ ∧ ρ < 1 ∧ ∀ᶠ L in evenLengths,
      ∀ i : Fin (L / 2 + 1),
        Physical.hsSquared (centeredBridgeComponent i (splitPullback t ht (D L))) ≤
          K * ρ ^ i.val := by
  obtain ⟨p, C, hp, hc, h⟩ := d.weight
  obtain ⟨ρ, M, hρ, lt, hm, est⟩ := exists_splitTransport_components t hp
  refine ⟨M * C ^ 2, ρ, by positivity, hρ, lt, ?_⟩
  filter_upwards [h, eventually_evenLengths] with L bound even i
  exact est even ⟨ht, le_rfl⟩ i bound (centeredBridgeComponent_vec i _).symm

end Blockade

/-- A translated density pulled back by the split transport represents a
quasilocal charge whenever its untransported columns admit fixed local
approximants and one positive exponential weight. -/
theorem BlockadeFamily.ql_of_splitDensity (H : BlockadeFamily .periodic)
    (even : ∀ L ∈ H.sizes, Even L) {t : ℝ} (ht : 0 ≤ t) (A : H.toPhysical.OperatorFamily)
    {D : ∀ L, Phys .periodic L} (d : SplitLocalDensity D) (B : ℕ)
    (avg : ∀ L hL, B ≤ L → H.toPhysical.translationAverage L hL (splitPullback t ht (D L)) =
      (L : ℂ)⁻¹ • A L hL) : H.toPhysical.QL A := by
  obtain ⟨K, ρ, hK, hρ, lt, bound⟩ := d.decay ht
  exact H.ql_of_translated_density even A (fun L => splitPullback t ht (D L)) B avg
    (d.pairingLimits ht) hK hρ lt bound

end
end Lean4QIntegrability
