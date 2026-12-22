module

public import Lean4QIntegrability.Core.Blockade.BridgeAlgebra
public import Lean4QIntegrability.Core.Blockade.Translation

/-! # Translation and convergence of fixed-endpoint densities -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

namespace Blockade

open Filter Topology

variable {L m : ℕ} (h : m + 2 ≤ L) (i : Fin L) (D : BridgeOperator m)

/-- One right translation moves the entire region, including both
endpoint bits, without changing the sector data. -/
theorem translation_bridgeRegion [NeZero L] :
    translation L * bridgeRegion h i D = bridgeRegion h (i + 1) D * translation L := by
  rw [translation, PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  ext x y
  obtain ⟨z, rfl⟩ := (shiftWord L).surjective y
  simp only [Matrix.submatrix_apply, id_eq, Equiv.symm_apply_apply, bridgeRegion_apply]
  have move (n : ℕ) : Chain.offset i n + 1 = Chain.offset (i + 1) n := by
    apply Fin.ext
    change ((i.val + n) % L + 1 % L) % L = ((i.val + 1 % L) % L + n) % L
    rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.mod_add_mod,
      Nat.add_right_comm i.val (1 % L), Nat.add_mod_mod]
  have word (x : Basis .periodic L) (j : Fin L) : (shiftWord L x).val j = x.val (j + 1) := rfl
  have inner (x : Basis .periodic L) :
      blockInterior i m (shiftWord L x).val = blockInterior (i + 1) m x.val := by
    funext j
    simp only [blockInterior, word, move]
  rw [inner, inner, word, word, move]
  apply if_congr _ rfl rfl
  constructor
  · intro agree k out
    obtain ⟨t, rfl⟩ := (Equiv.addRight 1 : Equiv.Perm (Fin L)).surjective k
    exact agree t fun j eq => out j ((move _).symm.trans (congrArg (· + 1) eq))
  intro agree k out
  exact agree (k + 1) fun j eq => out j (add_right_cancel ((move _).trans eq))

/-- Translation by any offset has the same covariance, including offsets
which wrap around the seam. -/
theorem translation_pow_bridgeRegion [NeZero L] (n : ℕ) :
    translation L ^ n * bridgeRegion h i D * (translation L ^ n).conjTranspose =
      bridgeRegion h (Chain.offset i n) D := by
  induction n with
  | zero =>
    have zero : Chain.offset i 0 = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
    simp [zero]
  | succ n ih =>
    have step : Chain.offset i n + 1 = Chain.offset i (n + 1) := by
      apply Fin.ext
      change ((i.val + n) % L + 1 % L) % L = (i.val + (n + 1)) % L
      rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]
    rw [pow_succ', Matrix.conjTranspose_mul, ← Matrix.mul_assoc,
      Matrix.mul_assoc (translation L) (translation L ^ n),
      Matrix.mul_assoc (translation L) (translation L ^ n * _), ih, translation_bridgeRegion,
      Matrix.mul_assoc, translation_unitary, Matrix.mul_one, step]

/-- Entrywise convergence in each sector gives entrywise convergence
of the common representative, even on words rejected by the blockade. -/
theorem tendsto_bridgeDensity {α : Type*} {l : Filter α}
    {d : α → BridgeOperator m} {D : BridgeOperator m}
    (lim : ∀ a z u v, Tendsto (fun t => d t a z u v) l (𝓝 (D a z u v)))
    (x y : Bits (m + 2)) :
    Tendsto (fun t => bridgeDensity (d t) x y) l (𝓝 (bridgeDensity D x y)) := by
  simp only [bridgeDensity, Matrix.of_apply, bridgeEntry]
  split_ifs
  · exact lim _ _ _ _
  · exact tendsto_const_nhds
  · exact tendsto_const_nhds

end Blockade

namespace BlockadeFamily

open Blockade

variable (H : BlockadeFamily .periodic) (L : ℕ) (hL : L ∈ H.sizes)

/-- The average of one compressed region is the uniform sum over all
starting sites, independently of where the initial region was placed. -/
theorem translationAverage_bridgeRegion {m : ℕ} (h : m + 2 ≤ L) (i : Fin L)
    (D : BridgeOperator m) :
    H.toPhysical.translationAverage L hL (bridgeRegion h i D) =
      (L : ℂ)⁻¹ • ∑ j, bridgeRegion h j D := by
  let : NeZero L := ⟨(H.positive L hL).ne'⟩
  unfold PhysicalChainFamily.translationAverage
  rw [H.toPhysical_translation]
  change (L : ℂ)⁻¹ • (∑ j ∈ Finset.range L,
    translation L ^ j * bridgeRegion h i D * (translation L ^ j).conjTranspose) = _
  simp only [translation_pow_bridgeRegion]
  congr 1
  rw [← Fin.sum_univ_eq_sum_range]
  exact Equiv.sum_comp (Equiv.addLeft i) fun j => bridgeRegion h j D

/-- A bridge with an odd number of interior sites gives a centered
radius-`r + 1` density without changing its sector operators. -/
theorem embedDensity_bridgeDensity (r : ℕ) (hr : r + 1 < L / 2)
    (D : BridgeOperator (2 * r + 1)) :
    H.toPhysical.embedDensity L hL (r + 1) hr (bridgeDensity D) =
      bridgeRegion (by omega : 2 * r + 1 + 2 ≤ L)
        (Chain.offset ⟨0, H.positive L hL⟩ (L - (r + 1))) D := by
  exact H.toPhysical_compress L hL
    (Op.embed (Chain.shift (Chain.offset ⟨0, H.positive L hL⟩ (L - (r + 1)))
      (by omega : 2 * r + 1 + 2 ≤ L)) (bridgeDensity D))

end BlockadeFamily

end
end Lean4QIntegrability
