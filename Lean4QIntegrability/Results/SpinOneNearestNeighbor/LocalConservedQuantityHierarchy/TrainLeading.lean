module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainGates

/-!
# The leading boundary of a transported insertion

Conjugation by the next regular gate changes the order-k coefficient
only through lower orders. After k steps all contributing lower orders
are disjoint from the new gate, except for one commutator at the boundary.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Highest PhysicalStrings
open PowerSeries
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section


theorem reverse_coeff_mul {R : Type} [Ring R] (n : ℕ) (A B : PowerSeries R) :
    coeff n (A * B) =
      ∑ p ∈ Finset.antidiagonal n, coeff p.2 A * coeff p.1 B := by
  rw [coeff_mul]
  refine Finset.sum_equiv (Equiv.prodComm ℕ ℕ) ?_ (fun _ _ => rfl)
  intro p
  simp [Finset.mem_antidiagonal, Nat.add_comm]

variable {B : Series 2} (reg : coeff 0 B = 1) (D : Series 2)

include reg

theorem coeff_step (m k : ℕ)
    (prior : ∀ j, j < k →
      coeff j (transport B D (m + 1)) = tail (m + 2) (coeff j (transport B D m))) :
    coeff k (transport B D (m + 1)) = tail (m + 2) (coeff k (transport B D m)) +
      ∑ p ∈ Finset.antidiagonal k, ⁅front (m + 1) (coeff p.1 B),
        tail (m + 2) (coeff p.2 (transport B D m))⁆ := by
  have eq := congrArg (coeff k) (transport_step reg D m)
  rw [reverse_coeff_mul, coeff_mul] at eq
  simp only [coeff_map] at eq
  cases k with
  | zero =>
    simpa only [antizero, Finset.sum_singleton, reg, map_one, one_mul,
      mul_one, Ring.lie_def, sub_self, add_zero] using eq
  | succ k =>
    rw [Finset.Nat.sum_antidiagonal_succ, Finset.Nat.sum_antidiagonal_succ] at eq
    simp only [reg, map_one, one_mul, mul_one] at eq
    rw [Finset.Nat.sum_antidiagonal_succ]
    simp only [reg, map_one, Ring.lie_def, one_mul, mul_one, sub_self, zero_add,
      Finset.sum_sub_distrib]
    rw [← add_sub_assoc, eq_sub_iff_add_eq]
    refine Eq.trans ?_ eq
    congr 1
    apply Finset.sum_congr rfl
    intro p hp
    have h := Finset.mem_antidiagonal.mp hp
    rw [prior p.2 (by omega)]

theorem stable (k m : ℕ) (bound : k ≤ m) :
    coeff k (transport B D (m + 1)) = tail (m + 2) (coeff k (transport B D m)) := by
  induction k using Nat.strong_induction_on generalizing m with
  | ind k ih =>
    rw [coeff_step reg D m k (fun j hj => ih j hj m (by omega))]
    suffices z : (∑ p ∈ Finset.antidiagonal k, ⁅front (m + 1) (coeff p.1 B),
        tail (m + 2) (coeff p.2 (transport B D m))⁆) = 0 by rw [z, add_zero]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hij
    have h : i + j = k := Finset.mem_antidiagonal.mp hij
    change ⁅front (m + 1) (coeff i B), tail (m + 2) (coeff j (transport B D m))⁆ = 0
    by_cases hz : i = 0
    · rw [hz, reg, map_one, Ring.lie_def, one_mul, mul_one, sub_self]
    cases m with
    | zero => omega
    | succ p =>
      rw [ih j (by omega) p (by omega)]
      exact (commute_tail _ _).lie_eq

def density (B D : Series 2) (k : ℕ) : Endo (k + 2) := coeff k (transport B D k)

theorem density_step (k : ℕ) :
    density B D (k + 1) =
      tail (k + 2) (coeff (k + 1) (transport B D k)) + growLeft (coeff 1 B) (density B D k) := by
  unfold density
  rw [coeff_step reg D k (k + 1) (fun j hj => stable reg D j k (by omega))]
  congr 1
  rw [Finset.sum_eq_single (1,k)]
  · rfl
  · rintro ⟨i,j⟩ hij diff
    have h : i + j = k + 1 := Finset.mem_antidiagonal.mp hij
    change ⁅front (k + 1) (coeff i B), tail (k + 2) (coeff j (transport B D k))⁆ = 0
    by_cases hz : i = 0
    · rw [hz, reg, map_one, Ring.lie_def, one_mul, mul_one, sub_self]
    have pos : i ≠ 1 := by
      intro a
      exact diff (Prod.ext a (show j = k by omega))
    cases k with
    | zero => omega
    | succ p =>
      rw [stable reg D j p (by omega)]
      exact (commute_tail _ _).lie_eq
  · simp [Finset.mem_antidiagonal, Nat.add_comm]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
