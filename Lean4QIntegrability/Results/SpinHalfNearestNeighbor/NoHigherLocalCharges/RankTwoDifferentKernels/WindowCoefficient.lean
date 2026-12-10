module

public import Lean4QIntegrability.Knowledge.Pauli.Locality
public import Lean4QIntegrability.Knowledge.Pauli.Window
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients

/-! A periodic sum keeps the original coefficient of a word marked at both ends:
on a ring with enough room, only the translate starting at its first site can contribute. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Chain (offset)

/-- A second window of the same length that covers both marked endpoints has the same start. -/
private theorem window_start {m N} (room : 2 * (m + 1) ≤ N) (s t : Fin N)
    (w v : PauliWord (m + 1)) (left : w 0 ≠ .I) (right : w (Fin.last m) ≠ .I)
    (same : placed s w = placed t v) : s = t := by
  have inside (d : Fin (m + 1)) (mark : w d ≠ .I) :
      ∃ e : Fin (m + 1), offset s d.val = offset t e.val := by
    by_contra! miss
    have hit := congrFun same (offset s d.val)
    rw [placed_at s w (by omega) d, placed_miss t v _ miss] at hit
    exact mark hit
  obtain ⟨a, ha⟩ := inside 0 left
  obtain ⟨b, hb⟩ := inside (Fin.last m) right
  simp only [Fin.val_zero, Chain.offset_zero] at ha
  change offset s m = offset t b.val at hb
  rw [ha, offset_add] at hb
  have dist := (offset_injective t (by omega : a.val + m < N) (by omega : b.val < N)).mp hb
  have az : a.val = 0 := by omega
  simpa only [az, Chain.offset_zero] using ha

/-- At every start on a ring at least twice as long as the density, a full-span word
reads precisely its coefficient in that density. The interior factors are arbitrary. -/
theorem coeff_translationSum_window {m N} (room : 2 * (m + 1) ≤ N) (s : Fin N)
    (w : PauliWord (m + 1)) (left : w 0 ≠ .I) (right : w (Fin.last m) ≠ .I)
    (A : Op (Fin 2) (Fin (m + 1))) :
    (placed s w).coeff (Chain.translationSum .periodic (by omega : m + 1 ≤ N) A) = w.coeff A := by
  classical
  have hm : m + 1 ≤ N := by omega
  have spans : A ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix (m + 1))) := by
    rw [PauliWord.span_all]
    exact Submodule.mem_top
  induction spans using Submodule.span_induction with
  | mem V hv =>
    obtain ⟨v, rfl⟩ := hv
    rw [XYZZeroField.translationSum_word, PauliWord.coeff_sum, Finset.sum_eq_single s]
    · rw [PauliWord.coeff_matrix, PauliWord.coeff_matrix]
      have eq : placed s w = placed s v ↔ w = v :=
        ⟨Results.XXZ.NoHigherLocalCharges.ZeroField.placed_inj hm s, congrArg (placed s)⟩
      simp only [eq]
    · intro t _ ne
      rw [PauliWord.coeff_matrix, ite_eq_right (fun h => ne (window_start room s t w v left right h).symm)]
    · simp
  | zero => simp [Chain.translationSum]
  | add A B _ _ ha hb =>
    simpa only [Chain.translationSum, Op.embed_add, Finset.sum_add_distrib, PauliWord.coeff_add]
      using congrArg₂ (· + ·) ha hb
  | smul c A _ ha =>
    rw [XYZZeroField.translationSum_smul, PauliWord.coeff_smul, PauliWord.coeff_smul, ha]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
