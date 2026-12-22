module

public import Lean4QIntegrability.Core.Blockade.RegionSign
public import Lean4QIntegrability.Core.Matrix.LogTrace

/-! # Boundary sites and trace orthogonality for sets of flips on a ring -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

open MatrixPath
open scoped Matrix.Norms.L2Operator MatrixOrder ComplexOrder

variable {L : ℕ} {i : Fin L} {s r c : Finset (Fin L)}

/-- The sites of `s` adjacent in either direction to a site of `c` on the ring. -/
def nearby (s c : Finset (Fin L)) : Finset (Fin L) :=
  s.filter fun i => ∃ j ∈ c, Chain.offset i 1 = j ∨ Chain.offset j 1 = i

theorem mem_nearby :
    i ∈ nearby s c ↔ i ∈ s ∧ ∃ j ∈ c, Chain.offset i 1 = j ∨ Chain.offset j 1 = i :=
  Finset.mem_filter

theorem nearby_subset (s c : Finset (Fin L)) : nearby s c ⊆ s :=
  Finset.filter_subset _ _

/-- Each site of `c` has at most two neighbours, also for rings of size one or two. -/
theorem card_nearby_le (s c : Finset (Fin L)) : (nearby s c).card ≤ 2 * c.card := by
  have sub : nearby s c ⊆ c.image (fun j => Chain.offset j (L - 1)) ∪
      c.image (fun j => Chain.offset j 1) := by
    intro i hi
    obtain ⟨_, j, hj, h | h⟩ := mem_nearby.mp hi
    · refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, hj, ?_⟩)
      rw [← h]
      ext
      simp only [Chain.offset_val, Nat.mod_add_mod, Nat.add_assoc, Nat.add_sub_of_le i.pos]
      simp [Nat.mod_eq_of_lt i.isLt]
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨j, hj, h⟩)
  rw [two_mul]
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add Finset.card_image_le Finset.card_image_le))

/-- Removing the neighbours suffices for commutation. A shared flip commutes with itself. -/
theorem commute_sdiff_nearby (s c : Finset (Fin L)) :
    Commute (∑ i ∈ s \ nearby s c, flip .periodic i) (∑ j ∈ c, flip .periodic j) := by
  refine Commute.sum_left _ _ _ fun i hi => Commute.sum_right _ _ _ fun j hj => ?_
  obtain ⟨mem, away⟩ := Finset.mem_sdiff.mp hi
  by_cases eq : i = j
  · subst j
    exact Commute.refl _
  exact flip_commute eq
    (fun h => away (mem_nearby.mpr ⟨mem, j, hj, Or.inl h⟩))
    (fun h => away (mem_nearby.mpr ⟨mem, j, hj, Or.inr h⟩))

/-- Trace orthogonality needs only disjointness. The flips on `c` may be adjacent
to sites of either logarithm generator, and the generators may overlap. -/
theorem trace_log_splitPositive_mul_flips (hs : Disjoint s c) (hr : Disjoint r c) (t : ℝ) :
    Matrix.trace (CFC.log (splitPositive (∑ i ∈ s, flip .periodic i)
      (∑ i ∈ r, flip .periodic i) t) * (∑ i ∈ c, flip .periodic i)) = 0 := by
  have herm (u : Finset (Fin L)) : (∑ i ∈ u, flip .periodic i).IsHermitian := by
    simp only [Matrix.IsHermitian, Matrix.conjTranspose_sum, (flip_hermitian _).eq]
  have away {u : Finset (Fin L)} (h : Disjoint u c) :
      Commute (∑ i ∈ u, flip .periodic i) (regionSign .periodic c) :=
    Commute.sum_left _ _ _ fun _ hi => flip_regionSign_of_notMem _ (Finset.disjoint_left.mp h hi)
  rw [Matrix.trace_mul_comm]
  apply trace_mul_eq_zero_of_unitary_neg (regionSign_unitary .periodic c)
  · rw [Finset.sum_mul, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ hi => flip_regionSign_of_mem _ hi
  · exact intertwine_log_splitPositive (herm s) (herm r) (herm s) (herm r)
      (away hs).eq (away hr).eq t

end Lean4QIntegrability.Blockade
