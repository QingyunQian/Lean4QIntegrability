module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainBraid
import Mathlib.Tactic.FinCases

/-!
# The inverse relation forced by the checked braid

A two-site matrix alternating with its neighbor under a one-site shift
is scalar. Evaluate the braid in both orders at opposite parameters.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)

private theorem shift_entry {A B : Bond} (h : leftBond A = rightBond B)
    (i j k l : Site) :
    A ![i,j] ![k,l] = if i = k then B ![j,0] ![l,0] else 0 := by
  have e := congrFun (congrFun h ![i,j,0]) ![k,l,0]
  simpa [leftBond_apply, rightBond_apply] using! e

theorem shifted_scalar {A B : Bond} (h : leftBond A = rightBond B)
    (g : leftBond B = rightBond A) : ∃ c : ℂ, A = c • (1 : Bond) := by
  refine ⟨A ![0,0] ![0,0], ?_⟩
  ext s t
  have eta (p : Config 2) : ![p 0,p 1] = p := by funext i; fin_cases i <;> rfl
  have e := shift_entry h (s 0) (s 1) (t 0) (t 1)
  rw [eta, eta, shift_entry g] at e
  rw [e, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  have eq : s = t ↔ s 0 = t 0 ∧ s 1 = t 1 := by simp [funext_iff, Fin.forall_fin_succ]
  by_cases h₀ : s 0 = t 0 <;> by_cases h₁ : s 1 = t 1 <;> simp [eq, h₀, h₁]

theorem Braid.inverse {A B : Bond} (h : Braid A 1 B) : leftBond (A * B) = rightBond (B * A) := by
  simp only [Braid, leftBond, rightBond, Op.embed_one, mul_one, one_mul] at h
  rwa [leftBond, rightBond, Op.embed_mul, Op.embed_mul]

theorem scalar_inverse {A B : Bond} (h : Braid A 1 B) (g : Braid B 1 A) :
    ∃ c : ℂ, A * B = c • (1 : Bond) :=
  shifted_scalar h.inverse g.inverse

theorem Braid.scale {A B E : Bond} (h : Braid E A B) (x y z : ℂ) :
    Braid (x • E) (y • A) (z • B) := by
  unfold Braid leftBond rightBond at *
  simp only [Op.embed_smul, smul_mul_assoc, mul_smul_comm, h]
  simp only [smul_smul, mul_comm, mul_left_comm, mul_assoc]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
