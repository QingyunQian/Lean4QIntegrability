module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainParity
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainHierarchy
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainRay

/-!
# From a unitary braid to pairwise commutation including adjoints
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section

theorem star_local {P : Gate} (r : regular P) (u : Unitary (series P) (series (dot P)))
    {m k : ℕ} (hk : k + 2 ≤ m + 1) :
    ∃ a b : ℂ, (localTerm P m k).conjTranspose =
      a • localTerm P m k + b • (1 : Endo (m + 1)) := by
  obtain ⟨z,hz⟩ := density_parity r u k
  let x : ℂ := (-1) ^ k
  have nx : x ≠ 0 := pow_ne_zero k (by norm_num)
  let D := density (series P) (series (dot P)) k
  have e : D.conjTranspose = x⁻¹ • D + (-(x⁻¹ * z)) • (1 : Endo (k + 2)) := by
    have t : x • D.conjTranspose = D - z • (1 : Endo (k + 2)) := by
      rw [← hz, sub_sub_cancel]
    rw [neg_smul, ← smul_smul, ← sub_eq_add_neg, ← smul_sub, ← t, inv_smul_smul₀ nx]
  refine ⟨x⁻¹, ((m + 1 : ℕ) : ℂ) * (-(x⁻¹ * z)), ?_⟩
  rw [localTerm, total, dite_eq_left hk]
  change (∑ i : Fin (m + 1), Op.embed (Chain.shift i hk) D).conjTranspose =
    x⁻¹ • (∑ i : Fin (m + 1), Op.embed (Chain.shift i hk) D) + _
  simp only [Matrix.conjTranspose_sum, Op.embed_conjTranspose, e, Op.embed_add,
    Op.embed_smul, Op.embed_one, Finset.sum_add_distrib, ← Finset.smul_sum,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← smul_smul ((m + 1 : ℕ) : ℂ), Nat.cast_smul_eq_nsmul,
    smul_comm (-(x⁻¹ * z)) (m + 1 : ℕ)]

theorem compatibility {P : Gate} (r : regular P) (braid : Spectral P)
    (u : Unitary (series P) (series (dot P))) : Compatible P := by
  have joint {m j k : ℕ} (hj : j + 2 ≤ m + 1) (hk : k + 2 ≤ m + 1) :
      Commute (localTerm P m j) (localTerm P m k) := by
    apply commute_total r _ _ j hj
    intro i
    symm
    apply commute_total r _ _ k hk
    intro l
    apply eval_commute _ _ l
    intro y
    exact (eval_commute _ (fun z => joint_of_braid P braid m z y) i).symm
  refine ⟨fun a b => joint a b, ?_⟩
  intro m j k hj hk
  obtain ⟨a,b,e⟩ := star_local r u hk
  rw [e]
  exact ((joint hj hk).smul_right a).add_right ((Commute.one_right _).smul_right b)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
