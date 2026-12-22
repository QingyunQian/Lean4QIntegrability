module

public import Lean4QIntegrability.Core.Blockade.SignedFlip
public import Lean4QIntegrability.Core.Blockade.SplitCutoff
public import Mathlib.Data.Int.Interval

/-! # A common finite list of nearby derivative sites on large rings -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

variable {L r : ℕ}

theorem signedSite_val {d : ℤ} (h : 0 < L) (lo : -(L : ℤ) < d) (hi : d < L) :
    ((signedSite d h).val : ℤ) = if 0 ≤ d then d else (L : ℤ) + d := by
  cases d with
  | ofNat n =>
    change (n : ℤ) < L at hi
    change ((signedSite (n : ℤ) h).val : ℤ) = _
    rw [signedSite_nat n (by omega)]
    simp
  | negSucc n =>
    change ((signedSite (-((n + 1 : ℕ) : ℤ)) h).val : ℤ) = _
    rw [signedSite_neg _ (by omega) (by omega), Chain.offset_val, Nat.zero_add,
      Nat.mod_eq_of_lt (by omega)]
    split <;> omega

/-- The first retained cutoff includes the two neighbors of the origin.
The large-ring hypothesis prevents double counting an antipodal site. -/
theorem sum_splitCutoff_eq_signed {G : Type*} [AddCommMonoid G] (r : ℕ)
    (large : 2 * (r + 1) < L) (f : Fin L → G) :
    (∑ j : Fin L with splitCutoff j ≤ r, f j) =
      ∑ d ∈ Finset.Icc (-(r + 1 : ℤ)) (r + 1), f (signedSite d (by omega : 0 < L)) := by
  have h : 0 < L := by omega
  have val (d : ℤ) (hd : d ∈ Finset.Icc (-(r + 1 : ℤ)) (r + 1)) :
      ((signedSite d h).val : ℤ) = if 0 ≤ d then d else (L : ℤ) + d := by
    rw [Finset.mem_Icc] at hd
    exact signedSite_val h (by omega) (by omega)
  symm
  refine Finset.sum_bij (fun d _ => signedSite d h) ?_ ?_ ?_ (fun _ _ => rfl)
  · intro d hd
    have eq := val d hd
    rw [Finset.mem_Icc] at hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    unfold splitCutoff
    split at eq <;> omega
  · intro d hd e he eq
    have left := val d hd
    have right := val e he
    rw [Finset.mem_Icc] at hd he
    rw [eq] at left
    split at left <;> split at right <;> omega
  intro j hj
  have nearDist : splitCutoff j ≤ r := (Finset.mem_filter.mp hj).2
  unfold splitCutoff at nearDist
  by_cases near : j.val ≤ r + 1
  · refine ⟨(j.val : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
    exact signedSite_nat j.val j.isLt
  let d := (j.val : ℤ) - L
  have hd : d ∈ Finset.Icc (-(r + 1 : ℤ)) (r + 1) := by
    rw [Finset.mem_Icc]
    unfold d
    omega
  refine ⟨d, hd, Fin.ext ?_⟩
  have eq := val d hd
  rw [ite_eq_right (show ¬0 ≤ d by unfold d; omega)] at eq
  unfold d at eq ⊢
  omega

end Lean4QIntegrability.Blockade
