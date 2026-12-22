module

public import Lean4QIntegrability.Core.Blockade.BridgeVarianceLimit
public import Lean4QIntegrability.Core.Blockade.BridgeVarianceLower

/-! # A finite test for positive limiting variance -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Filter Physical Topology

variable {m : ℕ} (D : BridgeOperator m)
  {α : Type*} {l : Filter α} [l.NeBot] {len : α → ℕ}

/-- A positive limiting variance density is detected by a single ring.
At least one spare site beyond the support of the commutator test makes
the converse valid. -/
theorem bridgeSum_variance_pos_iff (grow : Tendsto len l atTop)
    (fits : ∀ x, m + 2 ≤ len x) {c : ℝ}
    (lim : Tendsto (fun x => hsSquared (centered (∑ j, bridgeRegion (fits x) j D)) /
      len x) l (𝓝 c)) {L : ℕ} (large : 2 * m + 6 ≤ L) :
    0 < c ↔ ¬∃ z : ℂ,
      (∑ j, bridgeRegion (by omega : m + 2 ≤ L) j D) = z • 1 := by
  constructor
  · intro pos scalar
    have zero := (bridgeSum_scalar_iff_probe D large).mp scalar
    have vanishes : Tendsto (fun x =>
        hsSquared (centered (∑ j, bridgeRegion (fits x) j D)) / len x) l (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [grow.eventually (eventually_ge_atTop (2 * m + 5))] with x hx
      obtain ⟨z, eq⟩ := bridgeSum_scalar_of_probe (L := len x) D hx zero
      let : Nonempty (Basis .periodic (len x)) := ⟨⟨fun _ => 0, fun _ _ => Or.inl rfl⟩⟩
      simp only [eq, centered_scalar]
      simp [hsSquared, normalizedTrace]
    exact pos.ne' (tendsto_nhds_unique lim vanishes)
  intro nonscalar
  obtain ⟨d, pos, B, lower⟩ := exists_bridgeSum_variance_lower (L := L) D (by omega) nonscalar
  refine pos.trans_le (ge_of_tendsto lim ?_)
  filter_upwards [grow.eventually (eventually_ge_atTop B)] with x hx
  exact lower (len x) (fits x) hx

/-- The limit is the same for every way of sending the length to infinity.
The zero case includes nonzero densities whose translations cancel. -/
theorem exists_bridgeSum_variance (D : BridgeOperator m) :
    ∃ c : ℝ, 0 ≤ c ∧
      (∀ L (_ : 2 * m + 6 ≤ L), 0 < c ↔ ¬∃ z : ℂ,
        (∑ j, bridgeRegion (by omega : m + 2 ≤ L) j D) = z • 1) ∧
      ∀ {β : Type*} {f : Filter β} {s : β → ℕ}, Tendsto s f atTop →
        ∀ h : ∀ x, m + 2 ≤ s x, Tendsto (fun x =>
          hsSquared (centered (∑ j, bridgeRegion (h x) j D)) / s x) f (𝓝 c) := by
  let t := m + 2
  have grow := tendsto_add_atTop_nat t
  have fits : ∀ n : ℕ, m + 2 ≤ n + t := fun _ => Nat.le_add_left _ _
  obtain ⟨c, lim⟩ := exists_tendsto_bridgeSum_variance D grow fits
  refine ⟨c, ge_of_tendsto lim (Eventually.of_forall fun _ =>
      div_nonneg (hsSquared_nonneg _) (Nat.cast_nonneg _)),
    fun _ large => bridgeSum_variance_pos_iff D grow fits lim large, ?_⟩
  intro β f s gs h
  have sub : Tendsto (fun x => s x - t) f atTop := by
    refine tendsto_atTop.2 fun k => ?_
    filter_upwards [gs.eventually (eventually_ge_atTop (k + t))] with x hx
    omega
  refine (lim.comp sub).congr' (Eventually.of_forall fun x => ?_)
  dsimp only [Function.comp_apply]
  have move (k n : ℕ) (hk : m + 2 ≤ k) (hn : m + 2 ≤ n) (eq : k = n) :
      hsSquared (centered (∑ j, bridgeRegion hk j D)) / k =
        hsSquared (centered (∑ j, bridgeRegion hn j D)) / n := by subst n; rfl
  exact move _ _ _ _ (Nat.sub_add_cancel (h x))

end
end Lean4QIntegrability.Blockade
