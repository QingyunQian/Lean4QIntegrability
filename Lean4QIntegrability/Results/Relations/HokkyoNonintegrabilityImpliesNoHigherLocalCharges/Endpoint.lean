module

public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Tactic.FinCases

/-! The two commutator maps of a strict bond are injective on the
traceless one-site operators. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open HokkyoNonintegrability
attribute [local instance] LieRing.ofAssociativeRing

abbrev Traceless (d : ℕ) := LinearMap.ker (Matrix.traceLinearMap (Fin d) ℂ ℂ)

private theorem site_entry {d : ℕ} (X : Matrix (Fin d) (Fin d) ℂ) (i : Fin 2)
    (s t : Fin 2 → Fin d) : Op.site X i s t = X (s i) (t i) *
      ∏ a ∈ Finset.univ.erase i, (1 : Matrix (Fin d) (Fin d) ℂ) (s a) (t a) := by
  rw [Op.site, Op.tensor_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  apply Finset.prod_congr rfl
  intro a ha
  rw [Function.update_of_ne (Finset.ne_of_mem_erase ha)]

noncomputable def siteMap {d : ℕ} (i : Fin 2) :
    Matrix (Fin d) (Fin d) ℂ →ₗ[ℂ] Op (Fin d) (Fin 2) where
  toFun X := Op.site X i
  map_add' X Y := by ext s t; simp only [site_entry, Matrix.add_apply, add_mul]
  map_smul' c X := by ext s t; simp only [site_entry, Matrix.smul_apply, smul_eq_mul, RingHom.id_apply, mul_assoc]

/-- Extending a traceless endpoint by commuting it with an adjacent bond. -/
noncomputable def endpointMap {d : ℕ} (u : Op (Fin d) (Fin 2)) (i : Fin 2) :
    Traceless d →ₗ[ℂ] Op (Fin d) (Fin 2) where
  toFun X := ⁅u, siteMap i X.val⁆
  map_add' X Y := by simp only [Submodule.coe_add, map_add, lie_add]
  map_smul' c X := by simp only [Submodule.coe_smul, map_smul, lie_smul, RingHom.id_apply]

theorem endpointMap_injective {d : ℕ} {u : Op (Fin d) (Fin 2)}
    (inj : InjectiveInteraction u) (i : Fin 2) : Function.Injective (endpointMap u i) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro X vanishes
  have comm : Commute u (Op.site X.val i) := commute_iff_lie_eq.mpr vanishes
  apply Subtype.ext
  fin_cases i
  · exact (inj X.val X.property).1 comm
  · exact (inj X.val X.property).2 comm

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
