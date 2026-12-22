module

public import Lean4QIntegrability.Core.Blockade.HSFiber
public import Lean4QIntegrability.Core.Blockade.BridgeTraceLimit
public import Lean4QIntegrability.Core.Quasilocal.ApproxLimit

/-! # Common finite-region sections on even blockade rings -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix Filter Topology
open scoped InnerProductSpace

/-- Lengths tending to infinity on the even sublattice. -/
def evenLengths : Filter ℕ := atTop ⊓ 𝓟 {L | Even L}

instance : evenLengths.NeBot := by
  rw [evenLengths, ← frequently_mem_iff_neBot, frequently_atTop]
  exact fun n => ⟨n + n, Nat.le_add_right _ _, ⟨n, rfl⟩⟩

instance : evenLengths.IsCountablyGenerated := by
  unfold evenLengths
  infer_instance

theorem evenLengths_le_atTop : evenLengths ≤ atTop := inf_le_left

theorem eventually_evenLengths : ∀ᶠ L in evenLengths, Even L :=
  (eventually_principal.mpr (fun _ h => h) : ∀ᶠ L in 𝓟 {n : ℕ | Even n}, Even L).filter_mono
    inf_le_right

variable {r s : ℕ}

/-- One fixed list of sector matrices, realized at every sufficiently large volume. -/
def bridgeSection (D : BridgeOperator (2 * r + 1)) (L : ℕ) : HSFiber L :=
  if h : r + 1 < L / 2 then hsVector (centeredBridgeEquiv h D).val else 0

theorem bridgeSection_apply (D : BridgeOperator (2 * r + 1)) {L : ℕ} (h : r + 1 < L / 2) :
    bridgeSection D L = hsVector (centeredBridgeEquiv h D).val := by
  rw [bridgeSection, dite_eq_left h]

theorem eventually_room (r : ℕ) : ∀ᶠ L in evenLengths, r + 1 < L / 2 := by
  filter_upwards [(eventually_ge_atTop (2 * r + 4)).filter_mono evenLengths_le_atTop]
    with L hL
  omega

/-- Each section can be represented at any larger fixed radius. -/
theorem bridgeSection_enlarge (le : r ≤ s) (D : BridgeOperator (2 * r + 1)) :
    ∃ E : BridgeOperator (2 * s + 1), ∀ᶠ L in evenLengths, bridgeSection D L = bridgeSection E L := by
  induction le with
  | refl => exact ⟨D, Eventually.of_forall fun _ => rfl⟩
  | @step n hn ih =>
    obtain ⟨E, eq⟩ := ih
    refine ⟨bridgeExtend E, ?_⟩
    filter_upwards [eq, eventually_room (n + 1)] with L prev hL
    rw [prev]
    rw [bridgeSection_apply E (by omega : n + 1 < L / 2), bridgeSection_apply _ hL,
      centeredBridgeEquiv_extend]
    rfl

/-- Common test sections may be modified at lengths outside the filter. -/
def bridgeSections : Submodule ℂ (∀ L, HSFiber L) where
  carrier := {x | ∃ r, ∃ D : BridgeOperator (2 * r + 1), ∀ᶠ L in evenLengths, x L = bridgeSection D L}
  zero_mem' := by
    refine ⟨0, 0, ?_⟩
    filter_upwards [eventually_room 0] with L hL
    rw [bridgeSection_apply _ hL, map_zero]
    exact (hsVector_zero (L := L)).symm
  add_mem' := by
    rintro x y ⟨r, D, hx⟩ ⟨s, E, hy⟩
    obtain ⟨A, ha⟩ := bridgeSection_enlarge (le_max_left r s) D
    obtain ⟨B, hb⟩ := bridgeSection_enlarge (le_max_right r s) E
    refine ⟨max r s, A + B, ?_⟩
    filter_upwards [hx, hy, ha, hb, eventually_room (max r s)] with L eq₁ eq₂ eq₃ eq₄ h
    rw [Pi.add_apply, eq₁, eq₂, eq₃, eq₄, bridgeSection_apply A h, bridgeSection_apply B h,
      bridgeSection_apply _ h, map_add]
    exact (hsVector_add _ _).symm
  smul_mem' := by
    rintro c x ⟨r, D, hx⟩
    refine ⟨r, c • D, ?_⟩
    filter_upwards [hx, eventually_room r] with L eq h
    rw [Pi.smul_apply, eq, bridgeSection_apply D h, bridgeSection_apply _ h, map_smul]
    exact (hsVector_smul _ _).symm

theorem bridgeSection_mem (D : BridgeOperator (2 * r + 1)) :
    bridgeSection D ∈ bridgeSections := ⟨r, D, Eventually.of_forall fun _ => rfl⟩

theorem mem_bridgeSections {x : ∀ L, HSFiber L} :
    x ∈ bridgeSections ↔ ∃ r, ∃ D : BridgeOperator (2 * r + 1),
      ∀ᶠ L in evenLengths, ∃ h : r + 1 < L / 2, x L = hsVector (centeredBridgeEquiv h D).val := by
  constructor
  · rintro ⟨r, D, hx⟩
    refine ⟨r, D, ?_⟩
    filter_upwards [hx, eventually_room r] with L eq h
    exact ⟨h, eq.trans (bridgeSection_apply D h)⟩
  rintro ⟨r, D, hx⟩
  refine ⟨r, D, ?_⟩
  filter_upwards [hx] with L hL
  obtain ⟨h, eq⟩ := hL
  exact eq.trans (bridgeSection_apply D h).symm

theorem tendsto_inner_bridgeSection (D E : BridgeOperator (2 * r + 1)) :
    Tendsto (fun L => ⟪bridgeSection D L, bridgeSection E L⟫_ℂ) atTop
      (𝓝 (bridgeTraceLimit (star D * E))) := by
  rw [← tendsto_add_atTop_iff_nat (2 * r + 4)]
  have h (n : ℕ) : 2 * r + 1 + 2 ≤ n + (2 * r + 4) := by omega
  let i (n : ℕ) := centeredStart (L := n + (2 * r + 4)) (by omega) (r + 1)
  have lim := tendsto_bridgeInner (d := fun _ => D) (e := fun _ => E) (D := D) (E := E)
    (tendsto_add_atTop_nat (2 * r + 4)) h i (fun _ _ _ _ => tendsto_const_nhds)
      (fun _ _ _ _ => tendsto_const_nhds)
  refine lim.congr' (Eventually.of_forall fun n => ?_)
  have room : r + 1 < (n + (2 * r + 4)) / 2 := by omega
  dsimp only
  rw [bridgeSection_apply D room, bridgeSection_apply E room, inner_hsVector,
    centeredBridgeEquiv_apply, centeredBridgeEquiv_apply]

theorem innerLimits_bridgeSections : InnerLimits evenLengths bridgeSections := by
  rintro x ⟨r, D, hx⟩ y ⟨s, E, hy⟩
  obtain ⟨A, ha⟩ := bridgeSection_enlarge (le_max_left r s) D
  obtain ⟨B, hb⟩ := bridgeSection_enlarge (le_max_right r s) E
  refine ⟨_, ((tendsto_inner_bridgeSection A B).mono_left evenLengths_le_atTop).congr' ?_⟩
  filter_upwards [hx, hy, ha, hb] with L eq₁ eq₂ eq₃ eq₄
  rw [eq₁, eq₂, eq₃, eq₄]

end
end Lean4QIntegrability.Blockade
