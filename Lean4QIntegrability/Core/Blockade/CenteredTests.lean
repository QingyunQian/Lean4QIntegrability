module

public import Lean4QIntegrability.Core.Blockade.SectionTests
public import Lean4QIntegrability.Core.Quasilocal.Energy
public import Lean4QIntegrability.Core.Quasilocal.Translation

/-! # From local limits of a noncentered density to quasilocality -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Matrix Physical Filter Blockade
open scoped InnerProductSpace

namespace PhysicalChainFamily

variable (H : PhysicalChainFamily .periodic) (L : ℕ) (hL : L ∈ H.sizes)

theorem normalizedTrace_translationAverage (inv : H.ShiftInvariant L hL) (Y : H.Phys L hL) :
    normalizedTrace (H.translationAverage L hL Y) = normalizedTrace Y := by
  let T := H.translation L hL
  have unit : T ∈ unitaryGroup _ ℂ := mem_unitaryGroup_iff'.mpr (H.translation_unitary L hL inv).1
  have eq (k : ℕ) : (T ^ k * Y * (T ^ k)ᴴ).trace = Y.trace := by
    have adj : (T ^ k)ᴴ * T ^ k = 1 := mem_unitaryGroup_iff'.mp (pow_mem unit k)
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, adj, Matrix.one_mul]
  have ne : (L : ℂ) ≠ 0 := by exact_mod_cast (H.positive L hL).ne'
  simp only [normalizedTrace, translationAverage, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum,
    show ∀ k : ℕ, (H.translation L hL ^ k * Y * (H.translation L hL ^ k)ᴴ).trace = Y.trace from eq,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, inv_mul_cancel_left₀ ne]

theorem translationAverage_centered (inv : H.ShiftInvariant L hL) (Y : H.Phys L hL) :
    H.translationAverage L hL (centered Y) = centered (H.translationAverage L hL Y) := by
  have scalar := (Commute.one_right (H.translation L hL)).smul_right (normalizedTrace Y)
  rw [centered, H.translationAverage_sub, centered, H.normalizedTrace_translationAverage L hL inv,
    (H.translationAverage_eq_self_iff L hL inv _).mpr scalar]

end PhysicalChainFamily

namespace Blockade

theorem mem_bridgeSections_one :
    (fun L => hsVector (1 : Phys .periodic L)) ∈ bridgeSections := by
  refine mem_bridgeSections.mpr ⟨0, 1, ?_⟩
  filter_upwards [eventually_room 0] with L h
  exact ⟨h, by rw [map_one]; rfl⟩

/-- Subtracting the physical trace preserves convergence against every
fixed local test, since the identity is itself a common section. -/
theorem pairingLimits_centered {D : ∀ L, Phys .periodic L}
    (h : PairingLimits evenLengths bridgeSections (fun L => hsVector (D L))) :
    PairingLimits evenLengths bridgeSections (fun L => hsVector (centered (D L))) := by
  obtain ⟨a, ha⟩ := h _ mem_bridgeSections_one
  intro y hy
  obtain ⟨b, hb⟩ := h y hy
  obtain ⟨c, hc⟩ := innerLimits_bridgeSections _ hy _ mem_bridgeSections_one
  refine ⟨_, (hb.sub (ha.mul hc)).congr' ?_⟩
  filter_upwards with L
  simp only [centered, hsVector_sub, hsVector_smul, inner_sub_right, inner_smul_right,
    inner_hsVector, Matrix.conjTranspose_one, Matrix.one_mul]

/-- Centering removes precisely the scalar block. -/
theorem centeredBridgeComponent_centered {L : ℕ} (large : 2 ≤ L)
    (j : Fin (L / 2 + 1)) (X : Phys .periodic L) :
    centeredBridgeComponent j (centered X) =
      if j = 0 then 0 else centeredBridgeComponent j X := by
  rw [centered, ← centeredBridgeComponent_zero large X]
  apply Matrix.vec_inj.mp
  rw [centeredBridgeComponent_vec, vec_sub, Matrix.mulVec_sub, centeredBridgeComponent_vec,
    Matrix.mulVec_mulVec, (centeredBridgeBlocks_resolution L).mul]
  by_cases eq : j = 0
  · simp [eq]
  · simp [eq, centeredBridgeComponent_vec]

end Blockade

/-- A translation formula for the uncentered charge suffices. The scalar
part of the density is removed automatically. Both the translation
formula and the projection bound can have a finite size threshold. -/
theorem BlockadeFamily.ql_of_translated_density (H : BlockadeFamily .periodic)
    (even : ∀ L ∈ H.sizes, Even L) (A : H.toPhysical.OperatorFamily) (D : ∀ L, Phys .periodic L)
    (B : ℕ) (averaged : ∀ L hL, B ≤ L →
      H.toPhysical.translationAverage L hL (D L) = (L : ℂ)⁻¹ • A L hL)
    (tests : PairingLimits evenLengths bridgeSections (fun L => hsVector (D L)))
    {K ρ : ℝ} (hK : 0 < K) (hρ : 0 < ρ) (lt : ρ < 1)
    (bound : ∀ᶠ L in evenLengths, ∀ j : Fin (L / 2 + 1),
      hsSquared (centeredBridgeComponent j (D L)) ≤ K * ρ ^ j.val) : H.toPhysical.QL A := by
  have grow : Tendsto (fun L : H.sizes => L.val) H.toPhysical.lengthFilter evenLengths :=
    tendsto_inf.mpr ⟨tendsto_comap, tendsto_principal.mpr
      (Eventually.of_forall fun L => even L.val L.property)⟩
  obtain ⟨N, bN⟩ := (H.toPhysical.eventually_length_iff (fun L => ∀ j : Fin (L.val / 2 + 1),
    hsSquared (centeredBridgeComponent j (D L.val)) ≤ K * ρ ^ j.val)).mp (grow.eventually bound)
  let X : H.toPhysical.OperatorFamily := fun L _ => centered (D L)
  have conv := H.projectionTests_of_pairingLimits X even (pairingLimits_centered tests)
    (Eventually.of_forall fun _ => rfl)
  refine H.ql_of_projectionTests A X (max B (max 2 N)) ?_ conv hK hρ lt ?_
  · intro L hL large
    symm
    refine (H.toPhysical.translationAverage_centered L hL (H.toPhysical_shiftInvariant L hL)
      (D L)).trans ?_
    exact (congrArg centered (averaged L hL (by omega))).trans
      (Physical.centered_smul (L : ℂ)⁻¹ (A L hL))
  · intro L hL large j
    change hsSquared (centeredBridgeComponent j (centered (D L))) ≤ _
    rw [centeredBridgeComponent_centered (by omega)]
    split
    · simp only [hsSquared, Matrix.conjTranspose_zero, Matrix.zero_mul,
        normalizedTrace, Matrix.trace_zero, zero_div, Complex.zero_re]
      exact mul_nonneg hK.le (pow_nonneg hρ.le _)
    · exact bN L hL (by omega) j

end
end Lean4QIntegrability
