module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.MagnonSector

/-! Composition of finite hopping bands on a ring too long for a maximal path to wrap twice. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

private theorem hopDistance_injective {N : ℕ} (i : Fin N) : Function.Injective (hopDistance i) := by
  intro j l eq
  apply Fin.ext
  have := i.isLt
  have := j.isLt
  have := l.isLt
  unfold hopDistance at eq
  split_ifs at eq <;> omega

private theorem hop_geometry {N a b : ℕ} (room : 2 * (a + b) < N) (i l j : Fin N)
    (left : hopDistance i l ≤ a ∨ hopDistance l i ≤ a)
    (right : hopDistance l j ≤ b ∨ hopDistance j l ≤ b) :
    (hopDistance i j ≤ a + b ∨ hopDistance j i ≤ a + b) ∧
      (hopDistance i j = a + b → hopDistance i l = a ∧ hopDistance l j = b) := by
  have := i.isLt
  have := j.isLt
  have := l.isLt
  unfold hopDistance at *
  split_ifs at * <;> omega

private theorem corner_midpoint {N a b : ℕ} (room : 2 * (a + b) < N) (i j : Fin N)
    (dist : hopDistance i j = a + b) :
    ∃ l : Fin N, hopDistance i l = a ∧ hopDistance l j = b := by
  let l := Chain.offset i a
  refine ⟨l, ?_⟩
  have := i.isLt
  have := j.isLt
  have rem : l.val = if i.val + a < N then i.val + a else i.val + a - N := by
    change (i.val + a) % N = _
    split_ifs with h
    · exact Nat.mod_eq_of_lt h
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  unfold hopDistance at *
  simp only [rem]
  split_ifs at * <;> omega

/-- A confined one-flip operator has no hop outside the interval of signed displacements
from −k to k; all entries at the forward endpoint equal its front coefficient. -/
structure HopBand {N : ℕ} (A : Op Spin (Fin N)) (k : ℕ) (v : ℂ) : Prop where
  sector : preservesOneFlip A
  bound : ∀ i j : Fin N, k < hopDistance i j → k < hopDistance j i → A (oneFlip i) (oneFlip j) = 0
  front : ∀ i j : Fin N, hopDistance i j = k → A (oneFlip i) (oneFlip j) = v

private theorem within_of_ne {N a : ℕ} {A : Op Spin (Fin N)} {x : ℂ} (h : HopBand A a x)
    {i j : Fin N} (nz : A (oneFlip i) (oneFlip j) ≠ 0) : hopDistance i j ≤ a ∨ hopDistance j i ≤ a := by
  by_contra! no
  exact nz (h.bound i j no.1 no.2)

private theorem sector_mul {N : ℕ} {A B : Op Spin (Fin N)} (a : preservesOneFlip A) (b : preservesOneFlip B) :
    preservesOneFlip (A * B) := by
  intro i t outside
  rw [Matrix.mul_apply]
  apply Finset.sum_eq_zero
  intro s _
  by_cases inside : ∃ j, s = oneFlip j
  · obtain ⟨j, rfl⟩ := inside
    rw [b j t outside, mul_zero]
  · rw [a i s (not_exists.mp inside), zero_mul]

theorem HopBand.mul {N a b : ℕ} (room : 2 * (a + b) < N) {A B : Op Spin (Fin N)} {x y : ℂ}
    (hA : HopBand A a x) (hB : HopBand B b y) : HopBand (A * B) (a + b) (x * y) := by
  have product (i j : Fin N) : (A * B) (oneFlip i) (oneFlip j) =
      ∑ l : Fin N, A (oneFlip i) (oneFlip l) * B (oneFlip l) (oneFlip j) :=
    congrFun (congrFun (oneFlip_mul A B hA.sector) i) j
  refine ⟨sector_mul hA.sector hB.sector, ?_, ?_⟩
  · intro i j far back
    rw [product]
    apply Finset.sum_eq_zero
    intro l _
    by_contra ne
    obtain ⟨left, right⟩ := mul_ne_zero_iff.mp ne
    have := (hop_geometry room i l j (within_of_ne hA left) (within_of_ne hB right)).1
    omega
  · intro i j dist
    obtain ⟨l, al, bl⟩ := corner_midpoint room i j dist
    rw [product, Finset.sum_eq_single l]
    · rw [hA.front i l al, hB.front l j bl]
    · intro k _ kl
      by_contra ne
      obtain ⟨left, right⟩ := mul_ne_zero_iff.mp ne
      have e := (hop_geometry room i k j (within_of_ne hA left) (within_of_ne hB right)).2 dist
      exact kl (hopDistance_injective i (e.1.trans al.symm))
    · simp

theorem HopBand.sum {N k : ℕ} {ι : Type*} (S : Finset ι) (A : ι → Op Spin (Fin N)) (v : ι → ℂ)
    (h : ∀ i ∈ S, HopBand (A i) k (v i)) : HopBand (∑ i ∈ S, A i) k (∑ i ∈ S, v i) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i t outside
    simpa only [Matrix.sum_apply] using Finset.sum_eq_zero (s := S) (fun l hl => (h l hl).sector i t outside)
  · intro i j far back
    simpa only [Matrix.sum_apply] using Finset.sum_eq_zero (s := S) (fun l hl => (h l hl).bound i j far back)
  · intro i j dist
    simpa only [Matrix.sum_apply] using Finset.sum_congr rfl (fun l hl => (h l hl).front i j dist)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
