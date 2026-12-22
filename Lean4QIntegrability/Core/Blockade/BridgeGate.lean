module

public import Lean4QIntegrability.Core.Blockade.BridgeExtend
public import Lean4QIntegrability.Core.Blockade.BridgeTransport
public import Lean4QIntegrability.Core.Blockade.Commutator
public import Lean4QIntegrability.Core.Blockade.FlipLayer

/-! # Interior and exterior flip gates on fixed-endpoint regions -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L m : ℕ} (h : m + 2 ≤ L) (i : Fin L) (D : BridgeOperator m)

private theorem legal_of_bridgeDensity {x y : Bits L} (hy : Legal .periodic y)
    (nz : Op.embed (Chain.shift i h) (bridgeDensity D) x y ≠ 0) : Legal .periodic x := by
  have zero : Chain.shift i h 0 = i := Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  rw [Op.embed_apply, bridgeDensity, Matrix.of_apply] at nz
  simp only [Function.comp_apply, zero, ← ite_and] at nz
  split at nz
  · rename_i agree
    have off := (bridgeExterior_iff h i x y).mp agree
    rw [bridgeEntry] at nz
    split at nz
    · rename_i legal
      have good : LegalBridge (y i) (y (Chain.offset i (m + 1))) (blockInterior i m x) := by
        have endpoints := (bridgeExterior_iff h i x y).mpr off
        rw [← endpoints.2.1, ← endpoints.2.2]
        exact legal.1
      obtain ⟨w, inner, outer⟩ := exists_blockExtension h i ⟨y, hy⟩ _ good
      have eq : x = w.val := by
        funext k
        by_cases out : ∀ j : Fin m, Chain.offset i (j.val + 1) ≠ k
        · exact (off k out).trans (outer k out).symm
        push Not at out
        obtain ⟨j, rfl⟩ := out
        exact (congrFun inner j).symm
      exact eq.symm ▸ w.property
    exact False.elim (nz rfl)
  exact False.elim (nz rfl)

/-- Both directions preserve legality, including when the interval
crosses the seam or fills the entire ring. -/
theorem bridgeDensity_commute_projector :
    Commute (Op.embed (Chain.shift i h) (bridgeDensity D)) (projector .periodic L) := by
  rw [commute_iff_eq, projector_eq_diagonal]
  ext x y
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases nz : Op.embed (Chain.shift i h) (bridgeDensity D) x y ≠ 0
  · have eq : Legal .periodic x ↔ Legal .periodic y := by
      refine ⟨fun hx => legal_of_bridgeDensity h i (star D) hx ?_,
        fun hy => legal_of_bridgeDensity h i D hy nz⟩
      rw [bridgeDensity_conjTranspose, ← Op.embed_conjTranspose, Matrix.conjTranspose_apply]
      exact star_ne_zero.mpr nz
    simp only [eq, mul_comm]
  simp [not_ne_iff.mp nz]

/-- A flip immediately outside the endpoints still commutes. The
blockade test may read the endpoint, whose bit does not change. -/
theorem bridgeRegion_commute_flip (p : Fin L)
    (out : ∀ j : Fin (m + 2), Chain.shift i h j ≠ p) :
    Commute (bridgeRegion h i D) (flip .periodic p) := by
  have disj (j : Fin (m + 2)) (k : Fin 1) : Chain.shift i h j ≠ Chain.shift p p.pos k := by
    have eq : Chain.shift p p.pos k = p := Fin.ext (by
      simp [show k = 0 from Subsingleton.elim _ _, Nat.mod_eq_of_lt p.isLt])
    rw [eq]
    exact out j
  have comm := Op.embed_commute_of_disjoint _ _ disj (bridgeDensity D) singleX
  rw [commute_iff_eq, ← sub_eq_zero, ← Ring.lie_def, bridgeRegion, flip,
    ← compress_lie_of_commute_left (bridgeDensity_commute_projector h i D)]
  rw [fullFlip, comm.lie_eq, map_zero]

theorem bridgeAlgebra_flip_mem (j : Fin m) :
    flip .periodic (Chain.offset i (j.val + 1)) ∈ bridgeAlgebra h i :=
  ⟨fun a z => bridgeFlip a z j, bridgeRegion_flip h i j⟩

theorem bridgeAlgebra_flipFactor_mem (j : Fin m) (t : ℝ) :
    flipFactor .periodic t (Chain.offset i (j.val + 1)) ∈ bridgeAlgebra h i := by
  have hj := bridgeAlgebra_flip_mem h i j
  rw [flipFactor, ← Complex.coe_smul, ← Complex.coe_smul]
  exact (bridgeAlgebra h i).add_mem ((bridgeAlgebra h i).add_mem
    (bridgeAlgebra h i).one_mem ((bridgeAlgebra h i).smul_mem hj _))
    ((bridgeAlgebra h i).smul_mem ((bridgeAlgebra h i).mul_mem hj hj) _)

theorem bridgeAlgebra_commute_flip {Q : Phys .periodic L} (hq : Q ∈ bridgeAlgebra h i)
    (p : Fin L) (out : ∀ j : Fin (m + 2), Chain.shift i h j ≠ p) :
    Commute Q (flip .periodic p) := by
  obtain ⟨E, rfl⟩ := (mem_bridgeAlgebra_iff h i _).mp hq
  exact bridgeRegion_commute_flip h i E p out

theorem bridgeAlgebra_commute_flipFactor {Q : Phys .periodic L} (hq : Q ∈ bridgeAlgebra h i)
    (p : Fin L) (out : ∀ j : Fin (m + 2), Chain.shift i h j ≠ p) (t : ℝ) :
    Commute Q (flipFactor .periodic t p) := by
  have comm := bridgeAlgebra_commute_flip h i hq p out
  exact ((Commute.one_right _).add_right (comm.smul_right _)).add_right
    ((comm.mul_right comm).smul_right _)

theorem flipFactor_mul_neg (b : Boundary) (t : ℝ) (p : Fin L) :
    flipFactor b t p * flipFactor b (-t) p = 1 := by
  rw [← exp_smul_flip, ← exp_smul_flip, neg_smul,
    ← Matrix.exp_add_of_commute _ _ (Commute.refl (t • flip b p)).neg_right, add_neg_cancel, NormedSpace.exp_zero]

/-- Conjugation by a gate outside the region fixes every element of
the region algebra, including for gates adjacent to a marked endpoint. -/
theorem bridgeAlgebra_conjugate_outside {Q : Phys .periodic L} (hq : Q ∈ bridgeAlgebra h i)
    (p : Fin L) (out : ∀ j : Fin (m + 2), Chain.shift i h j ≠ p) (t : ℝ) :
    flipFactor .periodic t p * Q * flipFactor .periodic (-t) p = Q := by
  rw [(bridgeAlgebra_commute_flipFactor h i hq p out t).symm.eq,
    mul_assoc, flipFactor_mul_neg, mul_one]

/-- Interior conjugations stay in the same fixed-endpoint algebra. -/
theorem bridgeAlgebra_conjugate_inside {Q : Phys .periodic L} (hq : Q ∈ bridgeAlgebra h i)
    (j : Fin m) (t : ℝ) :
    flipFactor .periodic t (Chain.offset i (j.val + 1)) * Q *
      flipFactor .periodic (-t) (Chain.offset i (j.val + 1)) ∈ bridgeAlgebra h i :=
  (bridgeAlgebra h i).mul_mem
    ((bridgeAlgebra h i).mul_mem (bridgeAlgebra_flipFactor_mem h i j t) hq)
    (bridgeAlgebra_flipFactor_mem h i j (-t))

/-- A gate touching any site can cost at most one new guard on each side.
This includes both marked endpoints of the original segment. -/
theorem bridgeAlgebra_conjugate (room : m + 2 + 2 ≤ L) {Q : Phys .periodic L}
    (hq : Q ∈ bridgeAlgebra (by omega : m + 2 ≤ L) (Chain.offset i 1)) (p : Fin L) (t : ℝ) :
    flipFactor .periodic t p * Q * flipFactor .periodic (-t) p ∈ bridgeAlgebra room i := by
  have small : m + 2 ≤ L := by omega
  have member := bridgeAlgebra_mono room i hq
  by_cases onArc : ∃ j, Chain.shift (Chain.offset i 1) small j = p
  · obtain ⟨j, rfl⟩ := onArc
    have eq : Chain.shift (Chain.offset i 1) small j = Chain.offset i (j.val + 1) := by
      apply Fin.ext
      simp only [Chain.shift_apply, Chain.offset_val, Nat.mod_add_mod,
        Nat.add_right_comm i.val 1 j.val, Nat.add_assoc]
    rw [eq]
    exact bridgeAlgebra_conjugate_inside room i member j t
  rw [bridgeAlgebra_conjugate_outside small _ hq p (not_exists.mp onArc)]
  exact member

end
end Lean4QIntegrability.Blockade
