module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Bond
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Each column of the Perk–Schultz matrix is supported on the original word and
the word with the two colours exchanged. Thus right multiplication on a row
reduces the cubic relation to a scalar identity on three input colours. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond leftBond_apply rightBond_apply)

private noncomputable def step (q : ℂ) (i j : Fin 3) (a b : ℂ) : ℂ :=
  if i = j then 0 else (if i < j then q else q⁻¹) * a - b

private theorem pair_step (q : ℂ) (M : Bond) (x : Fin 2 → Fin 3) (i j : Fin 3) :
    (M * perK q) x ![i,j] = step q i j (M x ![i,j]) (M x ![j,i]) := by
  have eq (y : Fin 2 → Fin 3) (a b : Fin 3) :
      (y 0 = a ∧ y 1 = b) ↔ y = ![a,b] := by
    simp [funext_iff, Fin.forall_fin_succ]
  by_cases h : i = j
  · simp [step, Matrix.mul_apply, perK, h]
  simp [step, Matrix.mul_apply, perK, h, mul_sub, Finset.sum_sub_distrib,
    eq, mul_ite, mul_comm]

private abbrev Triple := Fin 3 → Fin 3

private theorem triple_eq (x : Triple) (i j k : Fin 3) :
    x = ![i,j,k] ↔ x 0 = i ∧ x 1 = j ∧ x 2 = k := by
  simp [funext_iff, Fin.forall_fin_succ]

private theorem left_step (q : ℂ) (M : Op (Fin 3) (Fin 3)) (x : Triple) (i j k : Fin 3) :
    (M * leftBond (perK q)) x ![i,j,k] =
      step q i j (M x ![i,j,k]) (M x ![j,i,k]) := by
  have entry (y : Triple) : leftBond (perK q) y ![i,j,k] =
      if i = j then 0 else
        (if y = ![i,j,k] then (if i < j then q else q⁻¹) else 0) -
        (if y = ![j,i,k] then 1 else 0) := by
    by_cases h : y 2 = k <;> simp [leftBond_apply, perK, triple_eq, h]
  by_cases h : i = j
  · subst j
    simp [step, Matrix.mul_apply, entry]
  simp [step, Matrix.mul_apply, entry, h, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_comm]

private theorem right_step (q : ℂ) (M : Op (Fin 3) (Fin 3)) (x : Triple) (i j k : Fin 3) :
    (M * rightBond (perK q)) x ![i,j,k] =
      step q j k (M x ![i,j,k]) (M x ![i,k,j]) := by
  have entry (y : Triple) : rightBond (perK q) y ![i,j,k] =
      if j = k then 0 else
        (if y = ![i,j,k] then (if j < k then q else q⁻¹) else 0) -
        (if y = ![i,k,j] then 1 else 0) := by
    by_cases h : y 0 = i <;> simp [rightBond_apply, perK, triple_eq, h]
  by_cases h : j = k
  · subst j
    simp [step, Matrix.mul_apply, entry]
  simp [step, Matrix.mul_apply, entry, h, mul_sub, Finset.sum_sub_distrib,
    mul_ite, mul_comm]

private theorem pair_scalar (q : ℂ) (hq : q ≠ 0) (i j : Fin 3) (a b : ℂ) :
    step q i j (step q i j a b) (step q j i b a) = (q + q⁻¹) * step q i j a b := by
  rcases lt_trichotomy i j with h | rfl | h
  · simp [step, h, h.ne, h.ne', h.not_gt, mul_sub,
      inv_mul_cancel_left₀ hq, add_mul]
    ring
  · simp [step]
  · simp [step, h, h.ne, h.ne', h.not_gt, mul_sub,
      mul_inv_cancel_left₀ hq, add_mul]
    ring

private abbrev Row := Fin 3 → Fin 3 → Fin 3 → ℂ

private noncomputable def onLeft (q : ℂ) (f : Row) (i j k : Fin 3) : ℂ :=
  step q i j (f i j k) (f j i k)

private noncomputable def onRight (q : ℂ) (f : Row) (i j k : Fin 3) : ℂ :=
  step q j k (f i j k) (f i k j)

private theorem triple_scalar (q : ℂ) (hq : q ≠ 0) (f : Row) (i j k : Fin 3) :
    onLeft q (onRight q (onLeft q f)) i j k - onRight q (onLeft q (onRight q f)) i j k =
      onLeft q f i j k - onRight q f i j k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    norm_num [onLeft, onRight, step, mul_sub, mul_assoc,
      inv_mul_cancel_left₀ hq, mul_inv_cancel_left₀ hq] <;> ring

public theorem perk_hecke (q : ℂ) (hq : q ≠ 0) : Hecke (perK q) (q + q⁻¹) where
  square := by
    have aux (M : Bond) (x : Fin 2 → Fin 3) (i j : Fin 3) :
        (M * perK q * perK q) x ![i,j] = (q + q⁻¹) * (M * perK q) x ![i,j] := by
      simp only [pair_step, pair_scalar q hq]
    ext x y
    have hy : ![y 0, y 1] = y := by funext a; fin_cases a <;> rfl
    simpa only [one_mul, hy, Matrix.smul_apply, smul_eq_mul] using aux 1 x (y 0) (y 1)
  braid := by
    have aux (M : Op (Fin 3) (Fin 3)) (x : Triple) (i j k : Fin 3) :
        (M * leftBond (perK q) * rightBond (perK q) * leftBond (perK q)) x ![i,j,k] -
          (M * rightBond (perK q) * leftBond (perK q) * rightBond (perK q)) x ![i,j,k] =
        (M * leftBond (perK q)) x ![i,j,k] - (M * rightBond (perK q)) x ![i,j,k] := by
      simp only [left_step, right_step]
      exact triple_scalar q hq (fun a b c => M x ![a,b,c]) i j k
    ext x y
    have hy : ![y 0, y 1, y 2] = y := by funext a; fin_cases a <;> rfl
    simpa only [one_mul, hy, Matrix.sub_apply] using aux 1 x (y 0) (y 1) (y 2)

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
