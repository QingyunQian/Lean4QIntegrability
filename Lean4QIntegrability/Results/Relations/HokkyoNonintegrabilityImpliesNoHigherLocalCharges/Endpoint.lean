module

public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.Tactic.FinCases

/-! The two commutator maps at a strict bond have linear left inverses on traceless
one-site operators. For each interior coefficient of a local density, an equality
of the left and right extensions determines a unique common shorter coefficient. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open HokkyoNonintegrability
open scoped TensorProduct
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

private theorem tensor_commute {A B C D : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] [AddCommGroup D]
      [Module ℂ A] [Module ℂ B] [Module ℂ C] [Module ℂ D]
      (f : A →ₗ[ℂ] B) (g : C →ₗ[ℂ] D) (Z : A ⊗[ℂ] C) :
      f.rTensor D (g.lTensor A Z) = g.lTensor B (f.rTensor C Z) := by
    change (f.rTensor D ∘ₗ g.lTensor A) Z = (g.lTensor B ∘ₗ f.rTensor C) Z
    simp

/-- Two injective endpoint maps act on separate factors of the same coefficient
tensor. Their extensions agree exactly when the two original coefficients are
obtained by extending one common tensor. -/
theorem factor_endpoint_tensor
    {E F G : Type*} [AddCommGroup E] [AddCommGroup F] [AddCommGroup G]
    [Module ℂ E] [Module ℂ F] [Module ℂ G]
    (left : E →ₗ[ℂ] F) (right : E →ₗ[ℂ] G)
    (hl : Function.Injective left) (hr : Function.Injective right)
    {X : F ⊗[ℂ] E} {Y : E ⊗[ℂ] G}
    (eq : right.lTensor F X = left.rTensor G Y) :
    ∃! C : E ⊗[ℂ] E, left.rTensor E C = X ∧ right.lTensor E C = Y := by
  obtain ⟨l, linv⟩ := left.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hl)
  obtain ⟨r, rinv⟩ := right.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr hr)
  have first := congrArg (r.lTensor F) eq
  rw [← LinearMap.lTensor_comp_apply, rinv, LinearMap.lTensor_id_apply, ← tensor_commute] at first
  have second := congrArg (l.rTensor G) eq
  rw [← LinearMap.rTensor_comp_apply, linv, LinearMap.rTensor_id_apply, tensor_commute] at second
  refine ⟨l.rTensor E X, ⟨?_, second⟩, ?_⟩
  · have equal := congrArg (l.rTensor E) first
    rw [← LinearMap.rTensor_comp_apply, linv, LinearMap.rTensor_id_apply] at equal
    rw [equal, ← first]
  · intro Z hZ
    rw [← hZ.1, ← LinearMap.rTensor_comp_apply, linv, LinearMap.rTensor_id_apply]

/-- The factorization for the bond itself, with an independent pair of coefficients
for each interior word and each position. The sign of either extension can be
absorbed in its input coefficient. -/
theorem factor_bond_endpoints {d : ℕ} {u : Op (Fin d) (Fin 2)} (inj : InjectiveInteraction u)
    {X : Op (Fin d) (Fin 2) ⊗[ℂ] Traceless d}
    {Y : Traceless d ⊗[ℂ] Op (Fin d) (Fin 2)}
    (eq : (endpointMap u 0).lTensor _ X = (endpointMap u 1).rTensor _ Y) :
    ∃! C : Traceless d ⊗[ℂ] Traceless d,
      (endpointMap u 1).rTensor _ C = X ∧ (endpointMap u 0).lTensor _ C = Y :=
  factor_endpoint_tensor _ _ (endpointMap_injective inj 1) (endpointMap_injective inj 0) eq

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
