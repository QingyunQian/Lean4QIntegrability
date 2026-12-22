module

public import Lean4QIntegrability.Core.Blockade.BridgeEmbedding
public import Lean4QIntegrability.Core.Blockade.Locality

/-! # Fixed-endpoint block matrices as compressed local operators

A matrix on each legal segment with prescribed endpoints determines a
single full-space density, independently of the ring length and exterior.
Its compression is characterized by its action on all fixed exteriors. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L m : ℕ}

/-- Each pair of endpoint bits selects an arbitrary operator on the legal
interior words. No exterior bits or ambient chain length occur in the data. -/
abbrev BridgeOperator (m : ℕ) :=
  ∀ a z : Fin 2, Matrix (BridgeBasis m a z) (BridgeBasis m a z) ℂ

/-- Extend a sector matrix by zero on illegal interior words. -/
def bridgeEntry (D : BridgeOperator m) (a z : Fin 2) (u v : Bits m) : ℂ :=
  if ok : LegalBridge a z u ∧ LegalBridge a z v
  then D a z ⟨u, ok.1⟩ ⟨v, ok.2⟩ else 0

theorem bridgeEntry_apply (D : BridgeOperator m) (a z : Fin 2) (u v : BridgeBasis m a z) :
    bridgeEntry D a z u.val v.val = D a z u v := by
  rw [bridgeEntry, dite_eq_left ⟨u.property, v.property⟩]

/-- A full-space density on the two endpoints and all intervening sites.
It fixes both endpoints and is zero outside the legal sectors. -/
def bridgeDensity (D : BridgeOperator m) : Op (Fin 2) (Fin (m + 2)) :=
  Matrix.of fun x y =>
    if x 0 = y 0 ∧ x (Fin.last (m + 1)) = y (Fin.last (m + 1)) then
      bridgeEntry D (x 0) (x (Fin.last (m + 1)))
        (fun j => x j.succ.castSucc) (fun j => y j.succ.castSucc)
    else 0

variable (h : m + 2 ≤ L) (i : Fin L) (D : BridgeOperator m)

/-- Place the same endpoint-preserving density on any arc of a legal ring. -/
def bridgeRegion : Phys .periodic L :=
  compress .periodic L (Op.embed (Chain.shift i h) (bridgeDensity D))

theorem bridgeRegion_local : bridgeRegion h i D ∈ localSpace .periodic L (m + 2) := by
  exact ⟨_, Chain.embed_shift_mem_rangeLE h le_rfl (Finset.mem_univ i) (bridgeDensity D), rfl⟩

/-- Agreement off the interior is agreement outside the whole segment
together with equality of its two marked endpoints. -/
theorem bridgeExterior_iff (x y : Bits L) :
    ((∀ k, (∀ j, Chain.shift i h j ≠ k) → x k = y k) ∧
      x i = y i ∧ x (Chain.offset i (m + 1)) = y (Chain.offset i (m + 1))) ↔
      ∀ k, (∀ j : Fin m, Chain.offset i (j.val + 1) ≠ k) → x k = y k := by
  have zero : Chain.shift i h 0 = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  constructor
  · rintro ⟨other, left, right⟩ k out
    by_cases image : ∃ j, Chain.shift i h j = k
    · obtain ⟨j, rfl⟩ := image
      cases j using Fin.lastCases with
      | last => exact right
      | cast j =>
        cases j using Fin.cases with
        | zero =>
          change x (Chain.shift i h 0) = y (Chain.shift i h 0)
          rwa [zero]
        | succ j => exact False.elim (out j rfl)
    exact other k (not_exists.mp image)
  intro outside
  refine ⟨fun k off => outside k (fun j => off j.succ.castSucc), outside i ?_, outside _ ?_⟩
  · intro j eq
    have e := (Chain.shift i h).injective (a₁ := j.succ.castSucc) (eq.trans zero.symm)
    have : j.val + 1 = 0 := congrArg Fin.val e
    omega
  intro j eq
  have e : j.succ.castSucc = Fin.last (m + 1) := (Chain.shift i h).injective eq
  have : j.val + 1 = m + 1 := congrArg Fin.val e
  omega

/-- The exterior, including both endpoints, must agree. The interior
contributes just the matrix element in the common sector. -/
theorem bridgeRegion_apply (x y : Basis .periodic L) :
    bridgeRegion h i D x y =
      if ∀ k, (∀ j : Fin m, Chain.offset i (j.val + 1) ≠ k) → x.val k = y.val k then
        bridgeEntry D (x.val i) (x.val (Chain.offset i (m + 1)))
          (blockInterior i m x.val) (blockInterior i m y.val)
      else 0 := by
  have zero : Chain.shift i h 0 = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  rw [bridgeRegion, compress_apply, Op.embed_apply, bridgeDensity, Matrix.of_apply]
  simp only [Function.comp_apply, zero, ← ite_and]
  exact if_congr (bridgeExterior_iff h i x.val y.val) rfl rfl

variable (x : Basis .periodic L)

private theorem bridgeRegion_entry (u v : BlockBasis i m x) :
    bridgeRegion h i D (extendBridge h i x u) (extendBridge h i x v) =
      D (x.val i) (x.val (Chain.offset i (m + 1))) u v := by
  have endpoints := ((bridgeExterior_iff h i _ _).mpr (extendBridge_outside h i x u)).2
  have inner (w : BlockBasis i m x) :
      blockInterior i m (extendBridge h i x w).val = w.val :=
    funext (extendBridge_inside h i x w)
  rw [bridgeRegion_apply, ite_eq_left, endpoints.1, endpoints.2, inner, inner, bridgeEntry_apply]
  intro k out
  rw [extendBridge_outside h i x u k out, extendBridge_outside h i x v k out]

/-- The compressed density realizes the prescribed operator on every
sector obtained by fixing all sites outside the interior. -/
theorem bridgeRegion_bridgeInclusion :
    bridgeRegion h i D * bridgeInclusion h i x =
      bridgeInclusion h i x * D (x.val i) (x.val (Chain.offset i (m + 1))) := by
  ext y v
  have lhs : (bridgeRegion h i D * bridgeInclusion h i x) y v =
      bridgeRegion h i D y (extendBridge h i x v) := by
    simp [Matrix.mul_apply, bridgeInclusion_apply]
  rw [lhs, Matrix.mul_apply]
  by_cases inside : ∃ w, y = extendBridge h i x w
  · obtain ⟨w, rfl⟩ := inside
    simp [bridgeInclusion_apply, (extendBridge_injective h i x).eq_iff, bridgeRegion_entry]
  rw [bridgeRegion_apply, ite_eq_right]
  · simp [bridgeInclusion_apply, not_exists.mp inside]
  intro agree
  apply inside
  rw [extendBridge_range]
  intro k out
  exact (agree k out).trans (extendBridge_outside h i x v k out)

/-- The original column in each fixed exterior already determines
the entire ring operator. -/
theorem eq_of_bridgeInclusion {A B : Phys .periodic L}
    (same : ∀ x, A * bridgeInclusion h i x = B * bridgeInclusion h i x) : A = B := by
  ext y x
  have col := congrArg (fun M => M y (originalBridge i m x)) (same x)
  simpa [Matrix.mul_apply, bridgeInclusion_original] using col

/-- A single full-space representative works at every length as soon as
the action on all fixed exteriors is given by the same sector data. -/
theorem eq_bridgeRegion_iff (A : Phys .periodic L) :
    A = bridgeRegion h i D ↔ ∀ x : Basis .periodic L, A * bridgeInclusion h i x =
      bridgeInclusion h i x * D (x.val i) (x.val (Chain.offset i (m + 1))) := by
  constructor
  · rintro rfl x
    exact bridgeRegion_bridgeInclusion h i D x
  intro same
  exact eq_of_bridgeInclusion h i fun x => (same x).trans
    (bridgeRegion_bridgeInclusion h i D x).symm

end
end Lean4QIntegrability.Blockade
