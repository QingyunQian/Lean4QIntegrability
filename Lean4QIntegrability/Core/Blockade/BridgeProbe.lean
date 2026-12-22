module

public import Lean4QIntegrability.Core.Blockade.SiteProbe
public import Lean4QIntegrability.Core.Blockade.BridgeGate
public import Mathlib.Data.Fin.Embedding

/-! # A one-site commutator of a translated bridge sum

The only translates that can contribute are those whose full interval
contains the probe. Their union fits in `2*m+3` sites. Placing one guard
on each side realizes the commutator in a fixed sector algebra, including
probes on the endpoints of the original regions. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix Chain

variable {L m : ℕ} (A : Op (Fin 2) (Fin 1)) (D : BridgeOperator m)

/-- A site strictly outside both endpoints commutes even when it is
adjacent to the region. The full bridge density preserves legality. -/
theorem bridgeRegion_commute_siteProbe (h : m + 2 ≤ L) (i p : Fin L)
    (out : ∀ j : Fin (m + 2), shift i h j ≠ p) :
    Commute (bridgeRegion h i D) (siteProbe A p) := by
  have disj (j : Fin (m + 2)) (k : Fin 1) : shift i h j ≠ shift p p.pos k := by
    have eq : shift p p.pos k = p := Fin.ext (by
      simp [show k = 0 from Subsingleton.elim _ _, Nat.mod_eq_of_lt p.isLt])
    rw [eq]
    exact out j
  have comm := Op.embed_commute_of_disjoint _ _ disj (bridgeDensity D) A
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, bridgeRegion, siteProbe,
    ← compress_lie_of_commute_left (bridgeDensity_commute_projector h i D), comm.lie_eq, map_zero]

private theorem offset_sum (i : Fin L) (a b : ℕ) :
    offset (offset i a) b = offset i (a + b) := by
  apply Fin.ext
  simp [Nat.add_assoc]

private theorem offset_back (i : Fin L) {a : ℕ} (ha : a ≤ L) :
    offset (offset i a) (L - a) = i := by
  rw [offset_sum, Nat.add_sub_of_le ha]
  apply Fin.ext
  simp [Nat.mod_eq_of_lt i.isLt]

private theorem place {t d k : ℕ} (h : t + 2 ≤ L) (i : Fin L)
    (fit : d + k ≤ t) (X : Op (Fin 2) (Fin k)) :
    bridgeRegion h i (bridgeRestrict (Op.embed ((Fin.natAddEmb d).trans (Fin.castLEEmb fit)) X)) =
      compress .periodic L (Op.embed (shift (offset (offset i 1) d) (by omega : k ≤ L)) X) := by
  have same : ((Fin.natAddEmb d).trans (Fin.castLEEmb fit)).trans (shift (offset i 1) (by omega : t ≤ L)) =
      shift (offset (offset i 1) d) (by omega : k ≤ L) := by
    ext j
    exact congrArg Fin.val (offset_sum (offset i 1) d j.val).symm
  rw [bridgeRegion_restrict, Op.embed_embed, same]

/-- A one-site matrix at the middle of a guarded `2*m+3` site window. -/
def bridgeProbe (m : ℕ) (A : Op (Fin 2) (Fin 1)) : BridgeOperator (2 * m + 3) :=
  bridgeRestrict (Op.embed ((Fin.natAddEmb (m + 1)).trans
    (Fin.castLEEmb (by omega : m + 1 + 1 ≤ 2 * m + 3))) A)

/-- The sum of exactly the translates that cover the middle site, in
coordinates independent of the ring length. -/
def bridgePanel (D : BridgeOperator m) : BridgeOperator (2 * m + 3) :=
  ∑ j : Fin (m + 2),
    bridgeRestrict (Op.embed ((Fin.natAddEmb j.val).trans
      (Fin.castLEEmb (by omega : j.val + (m + 2) ≤ 2 * m + 3))) (bridgeDensity D))

theorem bridgeRegion_probe (h : 2 * m + 5 ≤ L) (i : Fin L) :
    bridgeRegion (m := 2 * m + 3) h i (bridgeProbe m A) = siteProbe A (offset i (m + 2)) := by
  rw [bridgeProbe, place, offset_sum, show 1 + (m + 1) = m + 2 by omega]
  rfl

theorem bridgeRegion_panel (h : 2 * m + 5 ≤ L) (i : Fin L) :
    bridgeRegion (m := 2 * m + 3) h i (bridgePanel D) =
      ∑ j : Fin (m + 2), bridgeRegion (by omega : m + 2 ≤ L) (offset (offset i 1) j.val) D := by
  change bridgeRegionHom (m := 2 * m + 3) h i _ = _
  rw [bridgePanel, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [bridgeRegionHom_apply, place]
  rfl

private theorem probe_outside (h : 2 * m + 5 ≤ L) (i j : Fin L)
    (out : j ∉ Finset.univ.image (shift (offset i 1) (by omega : m + 2 ≤ L))) :
    ∀ k : Fin (m + 2), shift j (by omega : m + 2 ≤ L) k ≠ offset i (m + 2) := by
  intro k eq
  apply out
  let a : Fin (m + 2) := ⟨m + 1 - k.val, by omega⟩
  refine Finset.mem_image.mpr ⟨a, Finset.mem_univ _, ?_⟩
  have meet : offset (offset (offset i 1) a.val) k.val = offset j k.val := by
    rw [offset_sum, offset_sum, show 1 + (a.val + k.val) = m + 2 by unfold a; dsimp; omega]
    exact eq.symm
  have back := congrArg (fun p => offset p (L - k.val)) meet
  simpa only [shift_apply, offset_back _ (by omega : k.val ≤ L)] using back

/-- The commutator of a one-site probe with the whole translation sum
is a single copy of a fixed local commutator. -/
theorem siteProbe_lie_bridgeSum (h : 2 * m + 5 ≤ L) (i : Fin L) :
    ⁅siteProbe A (offset i (m + 2)),
      ∑ j : Fin L, bridgeRegion (by omega : m + 2 ≤ L) j D⁆ =
      bridgeRegion (m := 2 * m + 3) h i ⁅bridgeProbe m A, bridgePanel D⁆ := by
  let f := shift (offset i 1) (by omega : m + 2 ≤ L)
  let Y := siteProbe A (offset i (m + 2))
  let X (j : Fin L) := bridgeRegion (by omega : m + 2 ≤ L) j D
  have cut : (∑ j : Fin L, (Y * X j - X j * Y)) =
      ∑ k : Fin (m + 2), (Y * X (f k) - X (f k) * Y) := by
    rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) ?_,
      Finset.sum_image f.injective.injOn]
    intro j _ outside
    exact sub_eq_zero.mpr
      (bridgeRegion_commute_siteProbe A D _ j _ (probe_outside h i j outside)).symm.eq
  change ⁅Y, ∑ j, X j⁆ = bridgeRegionHom (m := 2 * m + 3) h i _
  rw [Ring.lie_def, Ring.lie_def, map_sub, map_mul, map_mul, bridgeRegionHom_apply,
    bridgeRegionHom_apply, bridgeRegion_probe, bridgeRegion_panel]
  simp only [Matrix.mul_sum, Matrix.sum_mul, ← Finset.sum_sub_distrib]
  exact cut

/-- Vanishing of the fixed-sector commutators makes the translation
sum scalar on every ring on which the full guarded patch fits. -/
theorem bridgeSum_scalar_of_probe (h : 2 * m + 5 ≤ L)
    (zero : ∀ A, ⁅bridgeProbe m A, bridgePanel D⁆ = 0) :
    ∃ z : ℂ, (∑ j : Fin L, bridgeRegion (by omega : m + 2 ≤ L) j D) = z • 1 := by
  apply scalar_of_commute_siteProbe
  intro A p
  have back : offset (offset p (L - (m + 2))) (m + 2) = p := by
    rw [offset_sum, Nat.sub_add_cancel (by omega)]
    exact Fin.ext (by simp [Nat.mod_eq_of_lt p.isLt])
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, ← back, siteProbe_lie_bridgeSum A D h,
    zero, bridgeRegion_zero]

/-- With one spare site the sector representation is faithful. Scalarity
then depends only on the density, independently of the ring length. -/
theorem bridgeSum_scalar_iff_probe (h : 2 * m + 6 ≤ L) :
    (∃ z : ℂ, (∑ j : Fin L, bridgeRegion (by omega : m + 2 ≤ L) j D) = z • 1) ↔
      ∀ A, ⁅bridgeProbe m A, bridgePanel D⁆ = 0 := by
  refine ⟨?_, bridgeSum_scalar_of_probe D (by omega)⟩
  rintro ⟨z, eq⟩ A
  let i : Fin L := ⟨0, by omega⟩
  apply bridgeRegion_injective (by omega : 2 * m + 3 + 2 ≤ L) i h
  rw [← siteProbe_lie_bridgeSum, eq, Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul,
    Matrix.mul_one, Matrix.one_mul, sub_self, bridgeRegion_zero]

end
end Lean4QIntegrability.Blockade
