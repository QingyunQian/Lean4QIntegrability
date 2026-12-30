module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainHierarchy
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainModels
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainInjective
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# Commuting local charges for the two zero-field exchanges
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy (Satisfies)
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
open PowerSeries

theorem generated (p : Parameters) (hv : p.v = 0) (h : Bond) (a b : ℂ)
    (eq : bondDensity p = a • h + b • (1 : Bond)) (N : ℕ) (fit : 2 ≤ N) :
    ∃ x y : ℂ, hamiltonian .periodic p N =
      x • Chain.translationSum .periodic fit h + y • (1 : Endo N) := by
  have ham : Chain.translationSum .periodic fit (bondDensity p) = hamiltonian .periodic p N :=
    (BLBQ.generates p hv).2 N fit fit
  refine ⟨a, (N : ℂ) * b, ?_⟩
  rw [← ham, eq, Chain.translationSum, Chain.translationSum]
  change (∑ i : Fin N, Op.embed (Chain.shift i fit) (a • h + b • (1 : Bond))) =
    a • (∑ i : Fin N, Op.embed (Chain.shift i fit) h) + _
  simp only [Op.embed_add, Op.embed_smul, Op.embed_one, Finset.sum_add_distrib,
    ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← smul_eq_mul, smul_assoc, Nat.cast_smul_eq_nsmul, smul_comm b N]

theorem tb_family (p : Parameters) (hp : tb p) : Satisfies (periodic.family p) := by
  obtain ⟨t, -, hK, hv⟩ := hp
  apply hierarchy rational_regular rational_normal p (strict _)
  · rw [rational_tangent]
    exact injective _ _ _ (by norm_num)
  · rw [rational_tangent]
    apply generated p hv _ (2 * (t : ℂ)) (10 * t / 3)
    rw [BLBQ.exchange_eq p hK]
    norm_num [combination]
    module

theorem pure_family (p : Parameters) (hp : pureBiquadratic p) : Satisfies (periodic.family p) := by
  obtain ⟨t, -, hK, hv⟩ := hp
  apply hierarchy tl_regular tl_normal p (strict _)
  · rw [tl_tangent]
    exact injective _ _ _ (by norm_num)
  · rw [tl_tangent]
    apply generated p hv _ (2 * (t : ℂ)) (4 * t / 3)
    rw [BLBQ.exchange_eq p hK]
    norm_num [combination]
    module

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
