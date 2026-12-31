module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.SplitBond
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Periodic bond densities are unique up to a one-site gradient

Two- and three-site rings suffice to compare two periodic representatives.
The difference is a one-site term minus its translate.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Gauge

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition
open Chain (translationSum shift)

noncomputable section

abbrev Site := Matrix (Fin 3) (Fin 3) ℂ
abbrev Pair := Fin 2 → Fin 3

def grad (X : Site) : Two := Op.site X 0 - Op.site X 1

private theorem two_sum (u : Two) (s t : Pair) :
    translationSum .periodic (by decide : 2 ≤ 2) u s t =
    u s t + u ![s 1, s 0] ![t 1, t 0] := by
  have on₀ (v : Pair) : v ∘ shift (0 : Fin 2) (by decide : 2 ≤ 2) = v := by
    funext a
    fin_cases a <;> rfl
  have on₁ (v : Pair) : v ∘ shift (1 : Fin 2) (by decide : 2 ≤ 2) = ![v 1, v 0] := by
    funext a
    fin_cases a <;> rfl
  have off (j : Fin 2) : ∀ i, (∀ a, shift j (by decide : 2 ≤ 2) a ≠ i) → s i = t i := by
    intro i hi
    have h : ∀ a, shift j (by decide : 2 ≤ 2) a ≠ i := hi
    have onto : ∀ j i : Fin 2, ∃ a, shift j (by decide : 2 ≤ 2) a = i := by decide
    obtain ⟨a, ha⟩ := onto j i
    exact (h a ha).elim
  simp only [translationSum, Boundary.starts, Fin.sum_univ_two, Matrix.add_apply, Op.embed_apply,
    on₀, on₁]
  rw [ite_eq_left (off 0), ite_eq_left (off 1)]

private theorem wrap (u : Two) (s t : Fin 3 → Fin 3) :
    Op.embed (shift (2 : Fin 3) (by decide : 2 ≤ 3)) u s t =
      if s 1 = t 1 then u ![s 2, s 0] ![t 2, t 0] else 0 := by
  have off : (∀ i, (∀ a, shift (2 : Fin 3) (by decide : 2 ≤ 3) a ≠ i) → s i = t i) ↔
      s 1 = t 1 := by
    constructor
    · exact fun h => h 1 (by decide)
    · intro h i hi
      fin_cases i
      · exact absurd rfl (hi 1)
      · exact h
      · exact absurd rfl (hi 0)
  have on (v : Fin 3 → Fin 3) : v ∘ shift (2 : Fin 3) (by decide : 2 ≤ 3) = ![v 2, v 0] := by
    funext a
    fin_cases a <;> rfl
  rw [Op.embed_apply, on, on]
  simp only [off]

private theorem three_sum (u : Two) (s t : Pair) :
    translationSum .periodic (by decide : 2 ≤ 3) u ![s 0, s 1, 0] ![t 0, t 1, 0] =
      u s t + (if s 0 = t 0 then u ![s 1, 0] ![t 1, 0] else 0) +
        (if s 1 = t 1 then u ![0, s 0] ![0, t 0] else 0) := by
  have pair (x : Pair) : ![x 0, x 1] = x := by funext j; fin_cases j <;> rfl
  simp only [translationSum, Boundary.starts, Fin.sum_univ_three, Matrix.add_apply]
  change leftBond u _ _ + rightBond u _ _ + _ = _
  rw [leftBond_apply, rightBond_apply, wrap]
  simp [pair]
  rfl

/-- Compare densities using just the two smallest rings in the catalog. -/
theorem gradient_of_equal (h k : Two)
    (h₂ : translationSum .periodic (by decide : 2 ≤ 2) h =
      translationSum .periodic (by decide : 2 ≤ 2) k)
    (h₃ : translationSum .periodic (by decide : 2 ≤ 3) h =
      translationSum .periodic (by decide : 2 ≤ 3) k) :
    ∃ X : Site, h = k + grad X := by
  let u := h - k
  have van {N : ℕ} (hn : 2 ≤ N)
      (eq : translationSum .periodic hn h = translationSum .periodic hn k) :
      translationSum .periodic hn u = 0 := by
    unfold translationSum at eq ⊢
    simp only [u, Op.embed_sub, Finset.sum_sub_distrib, eq, sub_self]
  have opp (i j : Fin 3) : u ![0, i] ![0, j] = -u ![i, 0] ![j, 0] := by
    have e := two_sum u ![0, i] ![0, j]
    rw [van _ h₂, Matrix.zero_apply] at e
    exact eq_neg_of_add_eq_zero_left e.symm
  let X : Site := Matrix.of fun i j => u ![i, 0] ![j, 0]
  refine ⟨X, ?_⟩
  rw [add_comm, ← sub_eq_iff_eq_add]
  change u = grad X
  ext s t
  have e := three_sum u s t
  rw [van _ h₃, Matrix.zero_apply, opp] at e
  simp only [grad, Matrix.sub_apply, Op.site, Op.tensor_apply, Fin.prod_univ_two, X]
  by_cases h₀ : s 0 = t 0 <;> by_cases h₁ : s 1 = t 1 <;>
    simp [h₀, h₁] at e ⊢ <;> linear_combination -e

theorem gradient {p : Parameters} {h k : Two}
    (hh : IsBondDensity (periodic.family p) h) (hk : IsBondDensity (periodic.family p) k) :
    ∃ X : Site, h = k + grad X :=
  gradient_of_equal h k
    ((hh.2 2 (show 2 ≤ 2 by decide) (by decide)).trans (hk.2 2 (show 2 ≤ 2 by decide) (by decide)).symm)
    ((hh.2 3 (show 2 ≤ 3 by decide) (by decide)).trans (hk.2 3 (show 2 ≤ 3 by decide) (by decide)).symm)

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Gauge
