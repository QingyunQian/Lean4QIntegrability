module

public import Lean4QIntegrability.Core.Lattice.Locality
public import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Tactic.Linarith

/-! A spin-preserving transition supported in a short circular window has a
well-defined signed displacement. Translating the window past the periodic
seam changes its ordinary first moment by a multiple of the ring length. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial

abbrev Config (N : ℕ) := Fin N → Fin 2

def number {N : ℕ} (s : Config N) : ℤ := ∑ i, ((s i).val : ℤ)
def moment {N : ℕ} (s : Config N) : ℤ := ∑ i, (i.val : ℤ) * (s i).val
def displacement {N : ℕ} (s t : Config N) : ℤ := (moment s - moment t).bmod N

private theorem restrict_sum {N m : ℕ} (e : Fin m ↪ Fin N) (f : Fin N → ℤ)
    (off : ∀ i, (∀ a, e a ≠ i) → f i = 0) : ∑ i, f i = ∑ a, f (e a) := by
  classical
  calc
    ∑ i, f i = ∑ i ∈ Finset.univ.map e, f i := by
      symm
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ h
      exact off i (fun a ha => h (Finset.mem_map.mpr ⟨a, Finset.mem_univ _, ha⟩))
    _ = _ := Finset.sum_map _ _ _

theorem number_sub_restrict {N m : ℕ} (e : Fin m ↪ Fin N) {s t : Config N}
    (off : ∀ i, (∀ a, e a ≠ i) → s i = t i) :
    number s - number t = number (s ∘ e) - number (t ∘ e) := by
  simp only [number, ← Finset.sum_sub_distrib, Function.comp_apply]
  apply restrict_sum e
  intro i hi
  simp [off i hi]

theorem abs_moment_sub_le {m : ℕ} (s t : Config m) :
    |moment s - moment t| ≤ (m : ℤ) ^ 2 := by
  simp only [moment, ← Finset.sum_sub_distrib, ← mul_sub]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ i : Fin m, |(i.val : ℤ) * ((s i).val - (t i).val)| ≤ ∑ _ : Fin m, (m : ℤ) := by
      apply Finset.sum_le_sum
      intro i _
      have si := (s i).isLt
      have ti := (t i).isLt
      have delta : |((s i).val : ℤ) - (t i).val| ≤ 1 := abs_le.mpr ⟨by omega, by omega⟩
      rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
      exact (mul_le_mul_of_nonneg_left delta (Int.natCast_nonneg _)).trans (by simp)
    _ = _ := by simp [sq]

private theorem balanced_eq {N : ℕ} {a b : ℤ} (modulo : a ≡ b [ZMOD N])
    (small : 2 * |b| < (N : ℤ)) : a.bmod N = b := by
  have bounds := abs_le.mp (le_refl |b|)
  apply (Int.bmod_eq_iff (by have := abs_nonneg b; omega : 0 < N)).mpr
  exact ⟨by omega, by omega, Int.modEq_iff_dvd.mp modulo⟩

theorem displacement_restrict {N m : ℕ} (j : Fin N) (fits : m ≤ N)
    (room : 2 * m ^ 2 < N) {s t : Config N}
    (off : ∀ i, (∀ a, Chain.shift j fits a ≠ i) → s i = t i)
    (neutral : number s = number t) :
    displacement s t = moment (s ∘ Chain.shift j fits) - moment (t ∘ Chain.shift j fits) := by
  let e := Chain.shift j fits
  let δ (a : Fin m) : ℤ := (s (e a)).val - ((t (e a)).val : ℤ)
  have noChange : ∑ a : Fin m, δ a = 0 := by
    simpa only [number, ← Finset.sum_sub_distrib, Function.comp_apply, δ, e] using
      (number_sub_restrict e off).symm.trans (sub_eq_zero.mpr neutral)
  have restrict : moment s - moment t = ∑ a : Fin m, ((e a).val : ℤ) * δ a := by
    simp only [moment, ← Finset.sum_sub_distrib, ← mul_sub]
    apply restrict_sum e
    intro i hi
    simp [off i hi]
  apply balanced_eq
  · rw [restrict]
    have congruence : (∑ a : Fin m, ((e a).val : ℤ) * δ a) ≡
        ∑ a : Fin m, ((j.val : ℤ) + a.val) * δ a [ZMOD N] := by
      apply Int.ModEq.sum
      intro a _
      apply Int.ModEq.mul_right
      change (((j.val + a.val) % N : ℕ) : ℤ) ≡ (j.val : ℤ) + a.val [ZMOD N]
      rw [Int.natCast_mod, Int.natCast_add]
      exact Int.mod_modEq _ _
    convert congruence using 1
    simp only [add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, noChange, mul_zero, zero_add,
      moment, ← Finset.sum_sub_distrib, ← mul_sub]
    rfl
  · have h := abs_moment_sub_le (s ∘ e) (t ∘ e)
    have hroom : 2 * (m : ℤ)^2 < N := by exact_mod_cast room
    change 2 * |moment (s ∘ e) - moment (t ∘ e)| < (N : ℤ)
    omega

/-- Two short transitions compose without wraparound even when their supports
are disjoint. Only the two displacement bounds enter the assertion. -/
theorem displacement_add {N : ℕ} {s u t : Config N}
    (small : 2 * (|displacement s u| + |displacement u t|) < (N : ℤ)) :
    displacement s t = displacement s u + displacement u t := by
  apply balanced_eq
  · have one : moment s - moment u ≡ displacement s u [ZMOD N] := (Int.bmod_emod).symm
    have two : moment u - moment t ≡ displacement u t [ZMOD N] := (Int.bmod_emod).symm
    simpa only [sub_add_sub_cancel] using one.add two
  · linarith [abs_add_le (displacement s u) (displacement u t)]

theorem displacement_reverse {N : ℕ} {s t : Config N}
    (small : 2 * |displacement s t| < (N : ℤ)) : displacement t s = -displacement s t := by
  apply balanced_eq
  · have eq : moment s - moment t ≡ displacement s t [ZMOD N] := (Int.bmod_emod).symm
    simpa only [neg_sub] using eq.neg
  · simpa

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial
