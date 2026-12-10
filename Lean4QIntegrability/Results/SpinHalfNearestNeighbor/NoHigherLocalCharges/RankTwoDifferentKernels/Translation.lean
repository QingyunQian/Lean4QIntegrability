module

public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Rotation

/-! A sum over all starts of an oriented bond is invariant under the ring shift
in the configuration-entry convention of the Hokkyo criterion. -/

namespace Lean4QIntegrability.HokkyoNonintegrability

open Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse

/-- Translating both configurations by one site preserves a periodic sum of
an arbitrary complex density, for any on-site dimension and block length. -/
public theorem translationInvariant_sum {d N m : ℕ} (hm : m ≤ N) (A : Op (Fin d) (Fin m)) :
    TranslationInvariant (Chain.translationSum .periodic hm A) := by
  classical
  let r := rot N 1
  have surj : Function.Surjective r := Finite.surjective_of_injective r.injective
  let e := Equiv.ofBijective r ⟨r.injective, surj⟩
  let H := Chain.translationSum .periodic hm A
  have moved : translate 1 H = H := by
    change translate 1 (∑ j : Fin N, Op.embed (Chain.shift j hm) A) =
      ∑ j : Fin N, Op.embed (Chain.shift j hm) A
    rw [map_sum]
    change (∑ j : Fin N, Op.embed (rot N 1) (Op.embed (Chain.shift j hm) A)) = _
    simp only [Op.embed_embed, shift_trans_rot]
    exact e.sum_comp (fun j => Op.embed (Chain.shift j hm) A)
  intro s t
  have outside : ∀ i, (∀ a, r a ≠ i) → s i = t i := by
    intro i miss
    obtain ⟨j, hj⟩ := surj i
    exact (miss j hj).elim
  have entries := congrArg (fun M : Op (Fin d) (Fin N) => M s t) moved
  change Op.embed r H s t = H s t at entries
  rwa [Op.embed_apply, ite_eq_left outside] at entries

end Lean4QIntegrability.HokkyoNonintegrability
