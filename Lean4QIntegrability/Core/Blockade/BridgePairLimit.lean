module

public import Lean4QIntegrability.Core.Blockade.BridgeTraceLimit

/-! # Normalized pair traces at fixed displacement

A fixed larger interval contains both windows, including when they
overlap. Compress each operator separately in the larger endpoint
sectors, then use multiplication within those sectors. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Chain Physical Filter Topology

variable {L m d s : ℕ}

private def placement (m : ℕ) (hs : s ≤ d) : Fin (m + 2) ↪ Fin (m + d + 2) where
  toFun j := ⟨s + j.val, by omega⟩
  inj' := by
    intro j k h
    have : s + j.val = s + k.val := congrArg Fin.val h
    exact Fin.ext (Nat.add_left_cancel this)

private def widen (hs : s ≤ d) (D : BridgeOperator m) : BridgeOperator (m + d + 2) :=
  bridgeRestrict (Op.embed (placement m hs) (bridgeDensity D))

private theorem offset_compose (j : Fin L) (p q : ℕ) :
    offset (offset j p) q = offset j (p + q) := by
  apply Fin.ext
  simp only [offset_val, Nat.mod_add_mod, Nat.add_assoc]

private theorem region_widen (h : m + d + 2 + 2 ≤ L) (i : Fin L) (hs : s ≤ d)
    (D : BridgeOperator m) :
    bridgeRegion h (offset i (L - 1)) (widen hs D) =
      bridgeRegion (by omega : m + 2 ≤ L) (offset i s) D := by
  have first : offset (offset i (L - 1)) 1 = i := by
    rw [offset_compose, Nat.sub_add_cancel (by omega)]
    exact Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  have place :
      (placement m hs).trans (shift i (by omega : m + d + 2 ≤ L)) =
        shift (offset i s) (by omega : m + 2 ≤ L) := by
    ext j
    exact congrArg Fin.val (offset_compose i s j.val).symm
  rw [widen, bridgeRegion_restrict, first, Op.embed_embed, place]
  rfl

/-- At any fixed displacement the pair has one limiting trace, independent
of both the sequence of ring lengths and the chosen origins. -/
theorem exists_tendsto_bridgeRegion_mul_offset (d : ℕ) (D E : BridgeOperator m) :
    ∃ c : ℂ, ∀ {α : Type*} {l : Filter α} {length : α → ℕ}, Tendsto length l atTop →
      ∀ (h : ∀ x, m + 2 ≤ length x) (i : ∀ x, Fin (length x)),
        Tendsto (fun x => normalizedTrace
          (bridgeRegion (h x) (i x) D * bridgeRegion (h x) (offset (i x) d) E)) l (𝓝 c) := by
  let C := widen (Nat.zero_le d) D * widen (le_refl d) E
  refine ⟨bridgeTraceLimit C, ?_⟩
  intro α l length grow h i
  have lim : Tendsto (fun x => ∑ a, ∑ z,
      (bridgeTraceWeight (length x) (m + d + 2) a z : ℂ) * (C a z).trace) l
      (𝓝 (bridgeTraceLimit C)) := by
    exact tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun z _ =>
      ((tendsto_bridgeTraceWeight (m + d + 2) a z).comp grow).ofReal.mul tendsto_const_nhds
  refine lim.congr' ?_
  filter_upwards [grow.eventually (eventually_ge_atTop (m + d + 2 + 2))] with x hx
  have zero : offset (i x) 0 = i x := Fin.ext (by simp [Nat.mod_eq_of_lt (i x).isLt])
  rw [← normalizedTrace_bridgeRegion hx (offset (i x) (length x - 1)) C,
    bridgeRegion_mul hx _ (widen (Nat.zero_le d) D) (widen (le_refl d) E),
    region_widen, region_widen, zero]

end
end Lean4QIntegrability.Blockade
