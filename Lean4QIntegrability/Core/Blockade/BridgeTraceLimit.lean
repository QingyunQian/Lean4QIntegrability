module

public import Lean4QIntegrability.Core.Blockade.BridgeExtend
public import Lean4QIntegrability.Core.Blockade.BridgeTrace

/-! # Limit of the normalized pairing on a fixed region -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix Physical Filter Topology

variable {m : ℕ} {α : Type*} {l : Filter α} {length : α → ℕ}
  {d e : α → BridgeOperator m} {D E : BridgeOperator m}

/-- The trace in the limit, with one weight per vector in each sector. -/
def bridgeTraceLimit (D : BridgeOperator m) : ℂ :=
  ∑ a, ∑ z, (bridgeLimitWeight m a z : ℂ) * (D a z).trace

/-- The block can move with the length and its entries can vary. -/
theorem tendsto_bridgeTrace (grow : Tendsto length l atTop) (h : ∀ x, m + 2 ≤ length x)
    (i : ∀ x, Fin (length x))
    (hd : ∀ a z u v, Tendsto (fun x => d x a z u v) l (𝓝 (D a z u v))) :
    Tendsto (fun x => normalizedTrace (bridgeRegion (h x) (i x) (d x))) l
      (𝓝 (bridgeTraceLimit D)) := by
  simp only [normalizedTrace_bridgeRegion, bridgeTraceLimit]
  refine tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun z _ =>
    ((tendsto_bridgeTraceWeight m a z).comp grow).ofReal.mul ?_
  exact tendsto_finsetSum _ fun u _ => hd a z u u

/-- Convergence of the complex normalized Hilbert–Schmidt pairing, with
both arguments allowed to vary independently. -/
theorem tendsto_bridgeInner (grow : Tendsto length l atTop) (h : ∀ x, m + 2 ≤ length x)
    (i : ∀ x, Fin (length x))
    (hd : ∀ a z u v, Tendsto (fun x => d x a z u v) l (𝓝 (D a z u v)))
    (he : ∀ a z u v, Tendsto (fun x => e x a z u v) l (𝓝 (E a z u v))) :
    Tendsto (fun x => normalizedTrace
        ((bridgeRegion (h x) (i x) (d x))ᴴ * bridgeRegion (h x) (i x) (e x))) l
      (𝓝 (bridgeTraceLimit (star D * E))) := by
  simp only [← bridgeRegion_conjTranspose, ← bridgeRegion_mul]
  refine tendsto_bridgeTrace (d := fun x => star (d x) * e x) grow h i fun a z u v => ?_
  change Tendsto (fun x => ((d x a z)ᴴ * e x a z) u v) l (𝓝 (((D a z)ᴴ * E a z) u v))
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
  exact tendsto_finsetSum _ fun w _ => (hd a z w u).star.mul (he a z w v)

/-- Normalization can be checked at every finite size and then passed to the limit. -/
theorem bridgeTraceLimit_one (m : ℕ) :
    bridgeTraceLimit (1 : BridgeOperator m) = 1 := by
  have h (n : ℕ) : m + 2 ≤ n + (m + 2) := by omega
  have lim := tendsto_bridgeTrace (d := fun _ => (1 : BridgeOperator m)) (D := 1)
    (tendsto_add_atTop_nat (m + 2)) h (fun _ => 0) fun _ _ _ _ => tendsto_const_nhds
  apply tendsto_nhds_unique lim
  refine tendsto_const_nhds.congr' (Eventually.of_forall fun n => ?_)
  let : Nonempty (Basis .periodic (n + (m + 2))) := ⟨⟨fun _ => 0, fun _ _ => Or.inl rfl⟩⟩
  dsimp only
  rw [bridgeRegion_one, normalizedTrace, Matrix.trace_one,
    div_self (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

/-- Adding guard sites changes neither the finite operator nor its limiting trace. -/
theorem bridgeTraceLimit_extend (D : BridgeOperator m) :
    bridgeTraceLimit (bridgeExtend D) = bridgeTraceLimit D := by
  have h (n : ℕ) : m + 2 + 2 ≤ n + (m + 2 + 2) := by omega
  let i (n : ℕ) : Fin (n + (m + 2 + 2)) := 0
  have grow := tendsto_add_atTop_nat (m + 2 + 2)
  have big := tendsto_bridgeTrace (d := fun _ => bridgeExtend D) (D := bridgeExtend D)
    grow h i fun _ _ _ _ => tendsto_const_nhds
  simp_rw [bridgeRegion_extend] at big
  exact tendsto_nhds_unique big (tendsto_bridgeTrace (d := fun _ => D) grow
    (fun n => by omega) (fun n => Chain.offset (i n) 1) fun _ _ _ _ => tendsto_const_nhds)

end
end Lean4QIntegrability.Blockade
