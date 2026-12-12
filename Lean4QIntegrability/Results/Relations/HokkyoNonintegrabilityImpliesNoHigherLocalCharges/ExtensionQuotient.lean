module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Basic.Complex.Basic
import Mathlib.Tactic.Abel
import Mathlib.Algebra.BigOperators.Fin

/-! For successive exact-range spaces, write D = right − left. A lower-order
correction changes the next commutator coefficient by an element of the range
of D. On the quotient by those corrections, both extensions agree and the
common extension is injective. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

variable {E : ℕ → Type*} [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)]

/-- Rank zero represents two-site endpoint coefficients. At any higher range the
two ways of growing a common shorter coefficient agree at opposite ends. -/
structure Extensions (E : ℕ → Type*) [∀ n, AddCommGroup (E n)] [∀ n, Module ℂ (E n)] where
  left (n : ℕ) : E n →ₗ[ℂ] E (n + 1)
  right (n : ℕ) : E n →ₗ[ℂ] E (n + 1)
  commute (n : ℕ) (X : E n) : right (n + 1) (left n X) = left (n + 1) (right n X)
  factor (n : ℕ) (X Y : E (n + 1)) : right (n + 1) X = left (n + 1) Y →
    ∃ Z : E n, X = left n Z ∧ Y = right n Z

namespace Extensions

variable (T : Extensions E)

abbrev difference (n : ℕ) := T.right n - T.left n

abbrev corrections (n : ℕ) := LinearMap.range (T.difference n)

abbrev Obstruction (n : ℕ) := E (n + 1) ⧸ T.corrections n

theorem right_mem_corrections_iff (n : ℕ) (Y : E (n + 1)) :
    T.right (n + 1) Y ∈ T.corrections (n + 1) ↔ Y ∈ T.corrections n := by
  constructor
  · rintro ⟨X, eq⟩
    change T.right _ X - T.left _ X = T.right _ Y at eq
    have same : T.right _ (X - Y) = T.left _ X := by rw [map_sub]; abel_nf at eq ⊢; grind
    obtain ⟨Z, hz, hx⟩ := T.factor n _ _ same
    refine ⟨Z, ?_⟩
    change T.right _ Z - T.left _ Z = Y
    rw [← hz, ← hx]
    abel
  · rintro ⟨X, rfl⟩
    refine ⟨T.right _ X, ?_⟩
    change T.right _ (T.right _ X) - T.left _ (T.right _ X) = T.right _ (T.right _ X - T.left _ X)
    rw [map_sub, T.commute]

/-- Add one bond, modulo changes made by shorter densities. -/
noncomputable def prolong (n : ℕ) : T.Obstruction n →ₗ[ℂ] T.Obstruction (n + 1) :=
  (T.corrections n).liftQ ((T.corrections (n + 1)).mkQ.comp (T.right (n + 1))) (by
    intro X hX
    change Submodule.Quotient.mk (T.right (n + 1) X) = 0
    exact (Submodule.Quotient.mk_eq_zero _).mpr ((T.right_mem_corrections_iff n X).mpr hX))

@[simp] theorem prolong_right (n : ℕ) (X : E (n + 1)) :
    T.prolong n ((T.corrections n).mkQ X) = (T.corrections (n + 1)).mkQ (T.right (n + 1) X) := rfl

theorem prolong_left (n : ℕ) (X : E (n + 1)) :
    T.prolong n ((T.corrections n).mkQ X) = (T.corrections (n + 1)).mkQ (T.left (n + 1) X) := by
  rw [prolong_right]
  exact (Submodule.Quotient.eq _).mpr ⟨X, rfl⟩

theorem prolong_injective (n : ℕ) : Function.Injective (T.prolong n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro y hy
  obtain ⟨X, rfl⟩ := (T.corrections n).mkQ_surjective y
  rw [prolong_right] at hy
  exact (Submodule.Quotient.mk_eq_zero _).mpr
    ((T.right_mem_corrections_iff n X).mp ((Submodule.Quotient.mk_eq_zero _).mp hy))

/-- If the leading equation at range two is one-dimensional, the same is true
at every range. The iterated left extensions are the highest boost densities. -/
def iterated (base : E 0) : (n : ℕ) → E n
  | 0 => base
  | n + 1 => T.left n (iterated base n)

theorem leading_multiple (base : E 0)
    (unique : ∀ X : E 0, T.right 0 X = T.left 0 X → ∃ c : ℂ, X = c • base)
    (n : ℕ) (X : E n) (eq : T.right n X = T.left n X) :
    ∃ c : ℂ, X = c • T.iterated base n := by
  induction n with
  | zero => exact unique X eq
  | succ n ih =>
    obtain ⟨Z, hl, hr⟩ := T.factor n X X eq
    obtain ⟨c, hc⟩ := ih Z (hr.symm.trans hl)
    exact ⟨c, by rw [hl, hc, map_smul]; rfl⟩

noncomputable def iteratedProlong : (n : ℕ) → T.Obstruction 0 →ₗ[ℂ] T.Obstruction n
  | 0 => LinearMap.id
  | n + 1 => (T.prolong n).comp (iteratedProlong n)

theorem iteratedProlong_injective (n : ℕ) : Function.Injective (T.iteratedProlong n) := by
  induction n with
  | zero => exact fun _ _ h => h
  | succ n ih => exact (T.prolong_injective n).comp ih

/-- At stage n an internal insertion is indexed by a bond 0 through n + 1.
In the top quotient its value is obtained by adding a bond to a shorter
insertion, except for the middle bond of a three-bond string. -/
structure Insertions where
  value (n s : ℕ) : E (n + 1)
  right (n s : ℕ) (before : s < n + 1) : value (n + 1) s = T.right (n + 1) (value n s)
  left (n s : ℕ) (after : 1 ≤ s) (inside : s ≤ n + 1) :
    value (n + 1) (s + 1) = T.left (n + 1) (value n s)
  middle : value 1 1 + value 1 1 = T.right 1 (value 0 1) + T.left 1 (value 0 0)

namespace Insertions

variable {T} (F : T.Insertions)

def atOrder (n s : ℕ) : T.Obstruction n := (T.corrections n).mkQ (F.value n s)

def base : T.Obstruction 0 := F.atOrder 0 0 + F.atOrder 0 1

private theorem right_step (n s : ℕ) (hs : s < n + 1) :
    F.atOrder (n + 1) s = T.prolong n (F.atOrder n s) := by
  rw [atOrder, F.right n s hs]
  rfl

private theorem left_step (n s : ℕ) (hs : 1 ≤ s) (ht : s ≤ n + 1) :
    F.atOrder (n + 1) (s + 1) = T.prolong n (F.atOrder n s) := by
  rw [atOrder, F.left n s hs ht]
  exact (T.prolong_left n _).symm

private theorem first (n : ℕ) : F.atOrder n 0 = T.iteratedProlong n (F.atOrder 0 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [F.right_step n 0 (by omega), ih]; rfl

private theorem last (n : ℕ) : F.atOrder n (n + 1) = T.iteratedProlong n (F.atOrder 0 1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [F.left_step n (n + 1) (by omega) le_rfl, ih]; rfl

private theorem interior (n s : ℕ) (hs : 1 ≤ s) (ht : s ≤ n) :
    F.atOrder n s + F.atOrder n s = T.iteratedProlong n F.base := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    by_cases small : s ≤ n
    · rw [F.right_step n s (by omega), ← map_add, ih s hs small]
      rfl
    have eq : s = n + 1 := by omega
    subst s
    cases n with
    | zero =>
      change (T.corrections 1).mkQ (F.value 1 1) + (T.corrections 1).mkQ (F.value 1 1) =
        T.prolong 0 (F.atOrder 0 0 + F.atOrder 0 1)
      rw [← map_add, F.middle, map_add, map_add, atOrder, atOrder, ← T.prolong_left, T.prolong_right]
      exact add_comm _ _
    | succ n =>
      rw [F.left_step (n + 1) (n + 1) (by omega) (by omega), ← map_add, ih (n + 1) (by omega) le_rfl]
      rfl

/-- Twice the internal commutator class at n + 2 bonds equals n + 2 copies of the
prolonged three-site class. This is the scalar that prevents a higher-order
correction from cancelling the obstruction at range three. -/
theorem sum_obstruction (n : ℕ) :
    (∑ s : Fin (n + 2), F.atOrder n s.val) + (∑ s : Fin (n + 2), F.atOrder n s.val) =
      (n + 2) • T.iteratedProlong n F.base := by
  rw [← Finset.sum_add_distrib, Fin.sum_univ_succ, Fin.sum_univ_castSucc]
  simp only [Fin.val_zero, Fin.val_succ, Fin.val_last, Fin.val_castSucc]
  have middle (j : Fin n) : F.atOrder n (j.val + 1) + F.atOrder n (j.val + 1) = T.iteratedProlong n F.base :=
    F.interior n _ (by omega) (by omega)
  simp_rw [middle]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, F.first, F.last]
  simp only [base, map_add, add_nsmul, two_nsmul]
  abel

end Insertions

end Extensions
end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
