module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.TransferFront
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.MagnonBand
import Mathlib.Algebra.GroupWithZero.Action.Units

/-! Physical single-flip bands at all cyclic positions, obtained by transporting
the forward matrix element with the regular shift. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin oneFlip spinCount hopDistance HopBand sitePermutation)

/-- The normalized transfer coefficients act within the one-flip sector. -/
theorem transferCoeff_preservesOneFlip {N : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (k : ℕ) :
    XXX.preservesOneFlip (transferCoeff q N k) := by
  intro i t outside
  have poly : normalizedPolynomial q N (oneFlip i) t = 0 := by
    apply Polynomial.funext
    intro u
    rw [normalized_entry_eval q u hq i.pos, Polynomial.eval_zero]
    suffices z : transfer q N (1 + u) (oneFlip i) (t ∘ (finRotate N).symm) = 0 by rw [z, mul_zero]
    by_contra ne
    have ice := transfer_ice (fun s : Spin => (s.val : ℂ)) q (1 + u) N _ _ ne
    have count : spinCount (oneFlip i) = spinCount (t ∘ (finRotate N).symm) := by
      exact_mod_cast ice
    rw [XXX.spinCount_oneFlip] at count
    have rotated : spinCount (t ∘ (finRotate N).symm) = spinCount t :=
      Equiv.sum_comp (finRotate N).symm (fun j => (t j).val)
    obtain ⟨j, equal⟩ := XXX.oneFlip_of_count t (rotated.symm.trans count.symm)
    exact outside j equal
  simp [transferCoeff, poly]

private theorem oneFlip_comp {N : ℕ} (e : Equiv.Perm (Fin N)) (i : Fin N) :
    oneFlip i ∘ e = oneFlip (e.symm i) := by
  funext j
  simp only [oneFlip, Function.comp_apply, Equiv.eq_symm_apply]

private theorem raw_hop_rotate {N : ℕ} (q z : ℂ) (hq : q ^ 2 - 1 ≠ 0) (i j : Fin N) :
    transfer q N z (oneFlip (finRotate N i)) (oneFlip (finRotate N j)) =
      transfer q N z (oneFlip i) (oneFlip j) := by
  have comm := transfer_commute q N z 1
  rw [transfer_one q N i.pos, Commute.smul_right_iff₀ (pow_ne_zero _ hq)] at comm
  let r := finRotate N
  have eq := congrArg (fun A : Op Spin (Fin N) => A (oneFlip i) (oneFlip (r j))) comm.eq
  unfold sitePermutation Equiv.Perm.permMatrix at eq
  simp only [PEquiv.mul_toMatrix_toPEquiv, PEquiv.toMatrix_toPEquiv_mul] at eq
  change transfer q N z (oneFlip i) (oneFlip (r j) ∘ r) =
    transfer q N z (oneFlip i ∘ r.symm) (oneFlip (r j)) at eq
  simpa only [oneFlip_comp, Equiv.symm_apply_apply, Equiv.symm_symm] using eq.symm

private theorem hop_rotate {N : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (k : ℕ) (i j : Fin N) :
    transferCoeff q N k (oneFlip (finRotate N i)) (oneFlip (finRotate N j)) =
      transferCoeff q N k (oneFlip i) (oneFlip j) := by
  apply congrArg (fun p : Polynomial ℂ => p.coeff k)
  apply Polynomial.funext
  intro u
  rw [normalized_oneFlip_eval q u hq, normalized_oneFlip_eval q u hq, raw_hop_rotate q _ hq]

/-- Every single-flip coefficient depends only on the clockwise cyclic distance. -/
theorem transferCoeff_translate {N : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (k : ℕ) (i j : Fin N) :
    let d := hopDistance i j
    let pos := i.pos
    let short : d < N := by
      dsimp [d, hopDistance]; have := i.isLt; have := j.isLt; split <;> omega
    transferCoeff q N k (oneFlip i) (oneFlip j) =
      transferCoeff q N k (oneFlip ⟨0, pos⟩) (oneFlip ⟨d, short⟩) := by
  let : NeZero N := ⟨i.pos.ne'⟩
  let d := hopDistance i j
  have short : d < N := by dsimp [d, hopDistance]; have := i.isLt; have := j.isLt; split <;> omega
  let x : Fin N := ⟨d, short⟩
  let r := finRotate N
  have invariant (m : ℕ) (s t : Fin N) :
      transferCoeff q N k (oneFlip ((r ^ m) s)) (oneFlip ((r ^ m) t)) =
        transferCoeff q N k (oneFlip s) (oneFlip t) := by
    induction m with
    | zero => rfl
    | succ m ih => rw [pow_succ', Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, hop_rotate q hq, ih]
  have first : (r ^ i.val) 0 = i := by
    rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate, finCycle_apply, zero_add]
  have second : (r ^ i.val) x = j := by
    rw [Equiv.Perm.coe_pow, ← finCycle_eq_finRotate_iterate, finCycle_apply]
    apply Fin.ext
    change (d + i.val) % N = j.val
    dsimp [d, hopDistance]
    have := i.isLt
    have := j.isLt
    split
    · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt j.isLt]
    · rw [Nat.sub_add_cancel (by omega), Nat.add_mod_left, Nat.mod_eq_of_lt j.isLt]
  have origin : (0 : Fin N) = ⟨0, i.pos⟩ := Fin.ext (Fin.val_zero _)
  have pair := invariant i.val 0 x
  rw [first, second, origin] at pair
  exact pair

/-- The nonconstant series has a zero constant band and the geometric leading
amplitude at every positive order that fits strictly inside half the ring. -/
theorem transfer_tail_band {N k : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (room : 2 * k < N) :
    HopBand (PowerSeries.coeff k (PowerSeries.mk (transferCoeff q N) - 1)) k
      (if k = 0 then 0 else (2 * q / (q ^ 2 - 1)) ^ k) := by
  rw [map_sub, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases z : k = 0
  · subst k
    simp only [transferCoeff_zero q hq N (by omega), ite_true, sub_self]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  simp only [z, ite_false, sub_zero]
  refine ⟨transferCoeff_preservesOneFlip q hq k, ?_, ?_⟩
  · intro i j far back
    have length : hopDistance i j + 2 ≤ N := by
      have := i.isLt
      have := j.isLt
      unfold hopDistance at *
      split_ifs at * <;> omega
    rw [transferCoeff_translate q hq k i j]
    exact transferCoeff_front_vanish q hq length far
  · intro i j dist
    rw [transferCoeff_translate q hq k i j]
    have length : k + 2 ≤ N := by omega
    subst k
    exact transferCoeff_front q hq length

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
