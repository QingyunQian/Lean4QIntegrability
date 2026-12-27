import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open Lean4QIntegrability Lean4QIntegrability.SpinOneNearestNeighbor

namespace ReviewChecks

def reference : Parameters → Prop :=
  fun (p : Parameters) => ∃ (lam t : ℝ), lam ≠ 0 ∧ 0 < t ∧ 2 * t * t = 1 ∧ (let a : Fin 8 → ℝ := fun i => if i = 0 then 1 else if i = 3 then t else 0; let b : Fin 8 → ℝ := fun i => if i = 1 then 1 else if i = 5 then -t else 0; ∀ i j : Fin 8, p.K i j = -lam * (a i * a j + b i * b j)) ∧ (∀ i : Fin 8, p.v i = if i = 4 then lam else 0)

private theorem firstEntry (i : Fin 8) :
    clockP i = if i = 0 then 1 else if i = 3 then 1 / Real.sqrt 2 else 0 := by
  fin_cases i <;> rfl

private theorem secondEntry (i : Fin 8) :
    clockQ i = if i = 1 then 1 else if i = 5 then -(1 / Real.sqrt 2) else 0 := by
  fin_cases i <;> first | rfl | norm_num [clockQ, neg_div]

private theorem fieldEntry (b : ℝ) (i : Fin 8) :
    diagonalField 0 b i = if i = 4 then b else 0 := by
  fin_cases i <;> rfl

theorem equivalent (p : Parameters) : potts p ↔ reference p := by
  have root : 2 * (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 := by
    rw [mul_assoc, ← sq, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  have pos : 0 < 1 / Real.sqrt 2 := by positivity
  simp only [potts, reference, ← Matrix.ext_iff, funext_iff, fieldEntry, clockSymm,
    Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    firstEntry, secondEntry]
  constructor
  · rintro ⟨t, ht, h, hv⟩
    exact ⟨t, _, ht, pos, root, h, hv⟩
  · rintro ⟨t, x, ht, hx, hq, h, hv⟩
    have he : x = 1 / Real.sqrt 2 := by nlinarith
    subst x
    exact ⟨t, ht, h, hv⟩

end ReviewChecks
