module

public import Lean4QIntegrability.Core.Lattice.Chain
public import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Abel

/-! # Local commutator sums on a ring

Each pair of nearby terms contributes its commutator, ordered in the positive
direction around the ring. The bracket of their sum with the Hamiltonian
reduces to terms on the arcs between the pairs. Only bilinearity, Jacobi and
the vanishing of distant brackets are needed. -/

namespace Lean4QIntegrability.Chain

open Finset

variable {A : Type*} [LieRing A] {L : ℕ} (h : Fin L → A) {s d : ℕ}

private theorem turn (i : Fin L) (a b : ℕ) :
    offset (offset i a) b = offset i (a + b) := by
  apply Fin.ext
  simp [Nat.add_assoc]

private theorem stay (i : Fin L) : offset i 0 = i := by
  apply Fin.ext
  simp [Nat.mod_eq_of_lt i.isLt]

private theorem lap (i : Fin L) : offset i L = i := by
  apply Fin.ext
  simp [Nat.mod_eq_of_lt i.isLt]

private theorem translate_sum {B : Type*} [AddCommMonoid B] [NeZero L]
    (f : Fin L → B) (a : ℕ) :
    ∑ i, f (offset i a) = ∑ i, f i := by
  have he (i : Fin L) : offset i a = i + Fin.ofNat L a := by
    apply Fin.ext
    simp [Fin.add_def, Fin.ofNat]
  simp only [he]
  exact Equiv.sum_comp (Equiv.addRight (Fin.ofNat L a)) f

private theorem all_starts {B : Type*} [AddCommMonoid B] [NeZero L]
    (f : Fin L → B) (i : Fin L) :
    ∑ j, f j = ∑ a ∈ Ico 0 L, f (offset i a) := by
  have he (j : Fin L) : offset i j.val = i + j := by
    apply Fin.ext
    simp [Fin.add_def]
  rw [Nat.Ico_zero_eq_range, ← Fin.sum_univ_eq_sum_range]
  simp only [he]
  exact (Equiv.sum_comp (Equiv.addLeft i) f).symm

private def triangle (a b c : ℕ) : A :=
  ∑ i, ⁅h (offset i a), ⁅h (offset i b), h (offset i c)⁆⁆

private theorem shift_triangle [NeZero L] (a b c t : ℕ) :
    triangle h a b c = triangle h (t + a) (t + b) (t + c) := by
  unfold triangle
  rw [← translate_sum (fun i => ⁅h (offset i a), ⁅h (offset i b), h (offset i c)⁆⁆) t]
  simp only [turn]

private theorem far_triangle
    (far : ∀ i k, s < k → k + s < L → ⁅h i, h (offset i k)⁆ = 0)
    {p : ℕ} (h₁ : d + s < p) (h₂ : p + s < L) :
    triangle h p 0 d = 0 := by
  apply sum_eq_zero
  intro i _
  have hp := far i p (by omega) h₂
  have hd := far (offset i d) (p - d) (by omega) (by omega)
  rw [turn, Nat.add_sub_of_le (by omega : d ≤ p)] at hd
  rw [stay, leibniz_lie, ← lie_skew (h (offset i p)) (h i), hp,
    ← lie_skew (h (offset i p)) (h (offset i d)), hd]
  simp

private theorem crossing (a b : ℕ) :
    triangle h 0 a b + triangle h b 0 a = triangle h a 0 b := by
  unfold triangle
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  rw [leibniz_lie, ← lie_skew (h (offset i b)) ⁅h (offset i 0), h (offset i a)⁆]
  abel

private theorem preceding [NeZero L] (hlen : 3 * s < L) :
    ∑ p ∈ Ico (L - s) L, triangle h p 0 d =
      ∑ p ∈ Ico 1 (s + 1), triangle h 0 p (p + d) := by
  refine sum_nbij' (L - ·) (L - ·) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [mem_Ico] at ha ⊢
    omega
  · intro a ha
    simp only [mem_Ico] at ha ⊢
    omega
  · intro a ha
    simp only [mem_Ico] at ha
    omega
  · intro a ha
    simp only [mem_Ico] at ha
    omega
  · intro a ha
    have ha' := (mem_Ico.mp ha).2.le
    rw [shift_triangle h a 0 d (L - a), Nat.sub_add_cancel ha', Nat.add_zero]
    unfold triangle
    simp only [lap, stay]

private theorem following :
    ∑ p ∈ Ico (d + 1) (d + s + 1), triangle h p 0 d =
      ∑ p ∈ Ico 1 (s + 1), triangle h (d + p) 0 d := by
  rw [sum_Ico_add (fun p => triangle h p 0 d) 1 (s + 1) d, Nat.add_comm 1 d,
    show s + 1 + d = d + s + 1 by omega]

/-- The two ends of the interval and each strictly interior term occur once.
The terms to the left and right are paired up later. -/
private theorem interval [NeZero L] (hlen : 3 * s < L)
    (far : ∀ i k, s < k → k + s < L → ⁅h i, h (offset i k)⁆ = 0)
    (hd : d ∈ Ico 1 (s + 1)) :
    ⁅∑ i, h i, ∑ i, ⁅h i, h (offset i d)⁆⁆ =
      (triangle h 0 0 d + triangle h d 0 d + ∑ p ∈ Ico 1 d, triangle h p 0 d) +
      (∑ p ∈ Ico 1 (s + 1), triangle h 0 p (p + d)) +
      (∑ p ∈ Ico 1 (s + 1), triangle h (d + p) 0 d) := by
  obtain ⟨hd₀, hd₁⟩ := mem_Ico.mp hd
  have start : ⁅∑ i, h i, ∑ i, ⁅h i, h (offset i d)⁆⁆ =
      ∑ p ∈ Ico 0 L, triangle h p 0 d := by
    unfold triangle
    rw [lie_sum, sum_comm (s := Ico 0 L)]
    apply sum_congr rfl
    intro i _
    rw [sum_lie, all_starts _ i, stay]
  have hz : ∑ p ∈ Ico (d + s + 1) (L - s), triangle h p 0 d = 0 := by
    apply sum_eq_zero
    intro p hp
    simp only [mem_Ico] at hp
    exact far_triangle h far (by omega) (by omega)
  rw [start, ← sum_Ico_consecutive _ (by omega : 0 ≤ d + 1) (by omega : d + 1 ≤ L),
    ← sum_Ico_consecutive _ (by omega : d + 1 ≤ d + s + 1) (by omega : d + s + 1 ≤ L),
    ← sum_Ico_consecutive _ (by omega : d + s + 1 ≤ L - s) (by omega : L - s ≤ L),
    hz, zero_add, preceding h hlen, following, sum_Ico_succ_top (Nat.zero_le d),
    ← sum_Ico_consecutive _ (by decide : 0 ≤ 1) hd₀, Nat.Ico_zero_eq_range, sum_range_one]
  abel

private theorem interior [NeZero L] (hlen : 3 * s < L)
    (far : ∀ i k, s < k → k + s < L → ⁅h i, h (offset i k)⁆ = 0) :
    ∑ d ∈ Ico 1 (s + 1), ∑ p ∈ Ico 1 (s + 1), triangle h d 0 (d + p) =
      ∑ d ∈ Ico 1 (s + 1), ∑ p ∈ Ico 1 d, triangle h p 0 d := by
  calc
    _ = ∑ d ∈ Ico 1 (s + 1), ∑ k ∈ Ico 1 (s + 1), if d < k then triangle h d 0 k else 0 := by
      apply sum_congr rfl
      intro d hd
      simp only [mem_Ico] at hd
      rw [sum_Ico_add (fun k => triangle h d 0 k) 1 (s + 1) d, ← sum_filter]
      symm
      apply sum_subset
      · intro k hk
        simp only [mem_filter, mem_Ico] at hk ⊢
        omega
      · intro k hk hno
        simp only [mem_filter, mem_Ico] at hk hno
        have hsk : s < k := by omega
        unfold triangle
        apply sum_eq_zero
        intro i _
        rw [stay, far i k hsk (by omega), lie_zero]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      simp only [mem_Ico] at hd
      rw [← sum_filter]
      congr 1
      ext k
      simp only [mem_filter, mem_Ico]
      omega

private theorem sides [NeZero L] (hlen : 3 * s < L)
    (far : ∀ i k, s < k → k + s < L → ⁅h i, h (offset i k)⁆ = 0) :
    (∑ d ∈ Ico 1 (s + 1), ∑ p ∈ Ico 1 (s + 1), triangle h 0 p (p + d)) +
    (∑ d ∈ Ico 1 (s + 1), ∑ p ∈ Ico 1 (s + 1), triangle h (d + p) 0 d) =
      ∑ d ∈ Ico 1 (s + 1), ∑ p ∈ Ico 1 d, triangle h p 0 d := by
  rw [sum_comm, ← sum_add_distrib, ← interior h hlen far]
  apply sum_congr rfl
  intro d _
  rw [← sum_add_distrib]
  exact sum_congr rfl fun p _ => crossing h d (d + p)

/-- In the bracket with a cyclic sum of local commutators, the two endpoints
enter once and each strictly intermediate term twice. The condition on `s`
keeps the neighbourhood of both endpoints inside a single turn of the ring. -/
public theorem sum_lie_current [NeZero L] (hlen : 3 * s < L)
    (far : ∀ i k, s < k → k + s < L → ⁅h i, h (offset i k)⁆ = 0) :
    ⁅∑ i, h i, ∑ i, ∑ d ∈ Ico 1 (s + 1), ⁅h i, h (offset i d)⁆⁆ =
      ∑ i, ∑ d ∈ Ico 1 (s + 1),
        ⁅h i + h (offset i d) + 2 • (∑ p ∈ Ico 1 d, h (offset i p)),
          ⁅h i, h (offset i d)⁆⁆ := by
  rw [sum_comm (s := univ), lie_sum, sum_comm (s := univ)]
  trans ∑ d ∈ Ico 1 (s + 1),
      ((triangle h 0 0 d + triangle h d 0 d + ∑ p ∈ Ico 1 d, triangle h p 0 d) +
      (∑ p ∈ Ico 1 (s + 1), triangle h 0 p (p + d)) +
      (∑ p ∈ Ico 1 (s + 1), triangle h (d + p) 0 d))
  · exact sum_congr rfl fun _ hd => interval h hlen far hd
  simp only [sum_add_distrib]
  rw [add_assoc _ (∑ d ∈ Ico 1 (s + 1), ∑ p ∈ Ico 1 (s + 1), triangle h 0 p (p + d)),
    sides h hlen far]
  simp only [triangle, stay, two_smul, add_lie, sum_lie, sum_add_distrib]
  rw [add_assoc]
  congr 1
  rw [← sum_add_distrib, ← sum_add_distrib]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]

end Lean4QIntegrability.Chain
