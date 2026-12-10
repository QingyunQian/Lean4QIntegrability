module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.EndpointPolynomial
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.EndpointMagnon
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.WeightedLogFront

/-! Single-flip matrix elements of the negative-endpoint transfer retain one
factor of the spectral variable per forward step. Their leading coefficients
give an exact nonzero logarithmic front on odd and even periodic rings. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint

open XXX (Spin oneFlip spinCount hopDistance HopBand)
open Polynomial

private theorem zero_of_count_ne {N : ℕ} (u : ℂ) (s t : Fin N → Spin)
    (diff : spinCount s ≠ spinCount t) : transfer N u s t = 0 := by
  have vanish (q : ℂ) : XXZAxialField.transfer q N (1 + (q + 1) * u) s t = 0 := by
    by_contra nz
    apply diff
    have ice := XXZAxialField.transfer_ice (fun a : Spin => (a.val : ℂ)) q (1 + (q + 1) * u) N s t nz
    exact_mod_cast ice
  have limit := tendsto_pi_nhds.mp (tendsto_pi_nhds.mp (tendsto_scaled_transfer N u) s) t
  simp only [Matrix.smul_apply, smul_eq_mul, vanish, mul_zero] at limit
  exact tendsto_nhds_unique limit tendsto_const_nhds

private theorem transferCoeff_preservesOneFlip {N : ℕ} (k : ℕ) :
    XXX.preservesOneFlip (transferCoeff N k) := by
  intro i t outside
  have poly : normalizedPolynomial N (oneFlip i) t = 0 := by
    apply Polynomial.funext
    intro u
    rw [normalized_entry_eval u i.pos, Polynomial.eval_zero]
    apply zero_of_count_ne
    rw [XXX.spinCount_oneFlip]
    have rotated : spinCount (t ∘ (finRotate N).symm) = spinCount t :=
      Equiv.sum_comp (finRotate N).symm (fun j => (t j).val)
    intro eq
    obtain ⟨j, equal⟩ := XXX.oneFlip_of_count t (rotated.symm.trans eq.symm)
    exact outside j equal
  simp [transferCoeff, poly]

private theorem normalized_oneFlip_eval {N : ℕ} (u : ℂ) (i j : Fin N) :
    (normalizedPolynomial N (oneFlip i) (oneFlip j)).eval u =
      transfer N u (oneFlip i) (oneFlip (finRotate N j)) := by
  rw [normalized_entry_eval u j.pos]
  congr 1
  funext k
  simp only [oneFlip, Function.comp_apply, Equiv.symm_apply_eq]

/-- Every single-flip entry of the normalized endpoint transfer, including
the backward step at the closing bond. -/
theorem oneFlip_polynomial {N : ℕ} (i j : Fin N) :
    normalizedPolynomial N (oneFlip i) (oneFlip j) =
      if finRotate N j = i then X * (1 - X) ^ (N - 1) + (1 - X) * X ^ (N - 1)
      else X ^ (hopDistance i j) * (1 - X) ^ (N - 2 - hopDistance i j) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero i.pos.ne'
  apply Polynomial.funext
  intro u
  rw [normalized_oneFlip_eval]
  by_cases near : finRotate (n + 1) j = i
  · rw [ite_eq_left near, near, oneFlip_diagonal]
    simp
  rw [ite_eq_right near]
  have il := i.isLt
  have jl := j.isLt
  by_cases last : j = Fin.last n
  · subst j
    rw [finRotate_last] at near ⊢
    have pos : (0 : Fin (n + 1)) < i := Fin.pos_iff_ne_zero.mpr (Ne.symm near)
    rw [(oneFlip_hopping u _ _ pos).2]
    have dist : hopDistance i (Fin.last n) = n - i.val := by simp [hopDistance, Nat.le_of_lt_succ il]
    have arc : n - 1 - (n - i.val) = i.val - 1 := by
      have : 0 < i.val := pos
      omega
    simp [dist, arc, mul_comm]
  · have step := Fin.val_lt_last last
    let j' : Fin (n + 1) := ⟨j.val + 1, by omega⟩
    have next : finRotate (n + 1) j = j' := finRotate_of_lt step
    rw [next] at near ⊢
    rcases lt_or_gt_of_ne near with earlier | later
    · have lt : j.val + 1 < i.val := earlier
      have d : hopDistance i j = n + 1 + j.val - i.val := by simp [hopDistance, show ¬i.val ≤ j.val by omega]
      rw [(oneFlip_hopping u j' i earlier).2]
      have x : i.val - j'.val - 1 = n + 1 - 2 - hopDistance i j := by rw [d]; dsimp [j']; omega
      have y : j'.val + (n + 1 - 1 - i.val) = hopDistance i j := by rw [d]; dsimp [j']; omega
      rw [x, y]
      simp [mul_comm]
    · have lt : i.val < j.val + 1 := later
      have d : hopDistance i j = j.val - i.val := by simp [hopDistance, show i.val ≤ j.val by omega]
      rw [(oneFlip_hopping u i j' later).1]
      have x : j'.val - i.val - 1 = hopDistance i j := by rw [d]; dsimp [j']; omega
      have y : i.val + (n + 1 - 1 - j'.val) = n + 1 - 2 - hopDistance i j := by rw [d]; dsimp [j']; omega
      rw [x, y]
      simp

private theorem rotate_distance {N : ℕ} (j : Fin N) :
    hopDistance (finRotate N j) j = N - 1 ∧ hopDistance j (finRotate N j) ≤ 1 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero j.pos.ne'
  by_cases last : j = Fin.last n
  · subst j
    rw [finRotate_last]
    simp only [hopDistance, Fin.val_zero, Fin.val_last, zero_le, ite_true, Nat.sub_zero]
    constructor
    · omega
    · by_cases z : n = 0
      · subst n
        decide
      · simp [show ¬n ≤ 0 by omega]
  · have step := Fin.val_lt_last last
    rw [finRotate_of_lt step]
    simp only [hopDistance]
    split_ifs <;> omega

private theorem transfer_tail_band {N k : ℕ} (room : 2 * k < N) :
    HopBand (PowerSeries.coeff k (transferSeries N - 1)) k (if k = 0 then 0 else 1) := by
  rw [map_sub, transferSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]
  by_cases zero : k = 0
  · subst k
    simp only [transferCoeff_zero N (by omega), ite_true, sub_self]
    exact ⟨fun _ _ _ => rfl, fun _ _ _ _ => rfl, fun _ _ _ => rfl⟩
  simp only [zero, ite_false, sub_zero]
  have positive : 0 < k := by omega
  refine ⟨transferCoeff_preservesOneFlip k, ?_, ?_⟩
  · intro i j far back
    have ne : finRotate N j ≠ i := by rintro rfl; have := (rotate_distance j).2; omega
    change (normalizedPolynomial N _ _).coeff k = 0
    rw [oneFlip_polynomial, ite_eq_right ne, Polynomial.coeff_X_pow_mul', ite_eq_right (by omega)]
  · intro i j front
    have ne : finRotate N j ≠ i := by rintro rfl; have := (rotate_distance j).1; omega
    change (normalizedPolynomial N _ _).coeff k = 1
    rw [oneFlip_polynomial, ite_eq_right ne, front]
    simp [Polynomial.coeff_X_pow_mul', Polynomial.coeff_zero_eq_eval_zero]

/-- The order-`k` logarithmic coefficient moves one spin forward by `k`
sites with amplitude `1/k` when the two arcs are distinct at that order. -/
theorem logCoeff_front {N k : ℕ} (pos : 0 < k) (room : 2 * k < N) (i j : Fin N)
    (dist : hopDistance i j = k) : logCoeff N k (oneFlip i) (oneFlip j) = 1 / (k : ℂ) := by
  simpa only [logCoeff, one_pow] using XXX.weighted_log_front (transferSeries N) 1 pos room
    (fun t ht => by simpa only [one_pow] using transfer_tail_band (N := N) (k := t) (by omega)) i j dist

/-- The nonzero front forces range strictly greater than `k`, already at
ring length `2k + 1`. -/
theorem logCoeff_not_mem_range {N k : ℕ} (pos : 0 < k) (room : 2 * k < N) :
    logCoeff N k ∉ Chain.rangeLE Spin .periodic N k := by
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨k, by omega⟩
  have front := logCoeff_front pos room i j (by simp [hopDistance, i, j])
  intro localQ
  have vanish := XXX.oneFlip_entry_zero_of_local i j (show 0 < k from pos)
    (show k ≤ k - 0 by omega) (show k ≤ N - (k - 0) by omega) localQ
  exact div_ne_zero one_ne_zero (Nat.cast_ne_zero.mpr pos.ne') (front.symm.trans vanish)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint
