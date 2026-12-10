module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.PeriodicEquation
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.WindowEquation

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
  (termResponse termResponse_zero termResponse_placed)

/-- A translated one- or two-letter word has zero response when both tested sites are identities. -/
theorem short_response_zero {m l} (short : l ≤ 2) (c : PauliWord m → ℂ) (w : PauliWord m)
    (j : Fin m) (v : PauliWord l) (first : w j = .I) (second : w (offset j 1) = .I) :
    termResponse c w (placed j v) = 0 := by
  apply termResponse_zero
  intro i
  by_cases hit : ∃ t : Fin l, i = offset j t.val
  · obtain ⟨t, rfl⟩ := hit
    have := t.isLt
    rcases (show t.val = 0 ∨ t.val = 1 by omega) with z | o
    · simpa [z] using Or.inl first
    · exact Or.inl (by simpa only [o] using second)
  · exact Or.inr (placed_miss j v i fun d e => hit ⟨d,e⟩)

/-- The sum of responses of translates of any one- or two-site interaction
can be computed entirely in a padded window. The coefficients are those of
the original ring and may depend on the starting site. -/
theorem sum_in_window {N m l} (narrow : m < N) (short : l ≤ 2) (start : Fin N)
    (c : PauliWord N → ℂ) (w : PauliWord m) (v : PauliWord l)
    (ends : ∀ i : Fin m, i.val = 0 ∨ i.val + 1 = m → w i = .I) :
    (∑ d : Fin m, termResponse (fun u => c (placed start u)) w (placed d v)) =
      ∑ i : Fin N, termResponse c (placed start w) (placed i v) := by
  classical
  let e (d : Fin m) := offset start d.val
  let f (i : Fin N) := termResponse c (placed start w) (placed i v)
  have inj : Function.Injective e := fun a b h =>
    Fin.ext ((offset_injective start (a.isLt.trans narrow) (b.isLt.trans narrow)).mp h)
  have succ_rel (i : Fin N) : ((offset i 1)-start).val = ((i-start).val+1) % N := by
    conv_lhs => rw [← offset_relative start i, offset_add, relative_offset]
  have next_off (i : Fin N) (hi : m ≤ (i-start).val+1) : placed start w (offset i 1) = .I := by
    by_cases inside : (i-start).val + 1 < N
    · apply placed_outside
      simpa only [succ_rel, Nat.mod_eq_of_lt inside] using hi
    · have last : (i-start).val+1 = N := by have := (i-start).isLt; omega
      have zero : ((offset i 1)-start).val = 0 := by simp [succ_rel, last]
      unfold placed
      split
      · exact ends _ (Or.inl zero)
      · rfl
  change _ = ∑ i, f i
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image e)) (f := f)]
  · rw [Finset.sum_image inj.injOn]
    apply Finset.sum_congr rfl
    intro d _
    change _ = termResponse c (placed start w) (placed (offset start d.val) v)
    by_cases fits : d.val + l ≤ m
    · rw [← placed_nested start d v fits narrow.le, termResponse_placed narrow.le]
    · have last : d.val + 1 = m := by have := d.isLt; omega
      have zero : (offset d 1).val = 0 := by simp [offset, last]
      rw [short_response_zero short _ _ _ _ (ends _ (Or.inr last)) (ends _ (Or.inl zero))]
      symm
      apply short_response_zero short
      · rw [placed_at start w narrow.le]; exact ends d (Or.inr last)
      · apply next_off
        simp [relative_offset, Nat.mod_eq_of_lt (d.isLt.trans narrow), last]
  · intro i _ outside
    have far : m ≤ (i-start).val := by
      by_contra! h
      exact outside (Finset.mem_image.mpr ⟨⟨_,h⟩, Finset.mem_univ _, offset_relative start i⟩)
    exact short_response_zero short _ _ _ _ (placed_outside start w i far) (next_off i (by omega))

/-- The full directed-exchange coefficient equation in a finite padded window
of a periodic chain, in the coordinates of the original project Hamiltonian. -/
theorem window_equation {N m} (narrow : m < N) (hN : 2 ≤ N) (p : Parameters)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic p N) Q)
    (start : Fin N) (w : PauliWord m)
    (ends : ∀ i : Fin m, i.val = 0 ∨ i.val + 1 = m → w i = .I) :
    let c := fun u => (placed start u).coeff Q
    (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
      ∑ d : Fin m, termResponse c w (placed d (![axis a, axis b] : PauliWord 2))) +
    (∑ a : Fin 3, (p.b a : ℂ) *
      ∑ d : Fin m, termResponse c w (placed d (![axis a] : PauliWord 1))) = 0 := by
  dsimp only
  have move {l : ℕ} (short : l ≤ 2) (v : PauliWord l) :
      (∑ d : Fin m, termResponse (fun u => (placed start u).coeff Q) w (placed d v)) =
      ∑ i : Fin N, (placed start w).response (placed i v) Q :=
    sum_in_window narrow short start (fun u => u.coeff Q) w v ends
  simp only [move (l := 2) (by decide), move (l := 1) (by decide)]
  have eq := conservation_equation hN p Q hc (placed start w)
  convert eq using 1
  congr 1
  simp_rw [Finset.mul_sum]
  conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
  exact Finset.sum_comm


end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
