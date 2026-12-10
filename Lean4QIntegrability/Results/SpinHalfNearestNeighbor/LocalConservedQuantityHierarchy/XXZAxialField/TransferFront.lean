module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.TransferPolynomial
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.OneMagnon

/-! The leading single-flip hop of every normalized six-vertex transfer coefficient. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField

open XXX (Spin oneFlip)
open Polynomial

/-- At separation k, the forward matrix element of the normalized transfer is
divisible by X^k. Its remaining polynomial is explicit, including the two
exchange vertices and all untouched vertices on the complementary arc. -/
theorem normalized_oneFlip_front {N k : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (room : k + 2 ≤ N) :
    normalizedPolynomial q N (oneFlip ⟨0, by omega⟩) (oneFlip ⟨k, by omega⟩) =
      X ^ k * (C (((q ^ 2 - 1) ^ N)⁻¹) * exchangePoly q ^ 2 *
        (C q * (2 + X)) ^ k * parallelPoly q ^ (N - 2 - k)) := by
  apply Polynomial.funext
  intro u
  let i : Fin N := ⟨0, by omega⟩
  let j : Fin N := ⟨k, by omega⟩
  let next : Fin N := ⟨k + 1, by omega⟩
  have rot : finRotate N j = next := by
    obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
    exact finRotate_of_lt (by omega)
  change (normalizedPolynomial q N (oneFlip i) (oneFlip j)).eval u = _
  rw [normalized_oneFlip_eval q u hq, rot, (oneFlip_hopping q (1 + u) i next (by
    change 0 < k + 1; omega)).1]
  have e : next.val - i.val - 1 = k := by simp [next, i]
  have f : i.val + (N - 1 - next.val) = N - 2 - k := by dsimp [next, i]; omega
  rw [e, f]
  simp only [parallelPoly, exchangePoly, parallelWeight, antiparallelWeight, exchangeWeight,
    Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_ofNat]
  rw [show q * ((1 + u) ^ 2 - 1) = u * (q * (2 + u)) by ring, mul_pow u (q * (2 + u))]
  ring

/-- Before order k there is no forward hop over k sites. -/
theorem transferCoeff_front_vanish {N k m : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0)
    (room : k + 2 ≤ N) (early : m < k) :
    transferCoeff q N m (oneFlip ⟨0, by omega⟩) (oneFlip ⟨k, by omega⟩) = 0 := by
  change (normalizedPolynomial q N _ _).coeff m = 0
  rw [normalized_oneFlip_front q hq room, Polynomial.coeff_X_pow_mul']
  simp [Nat.not_le.mpr early]

/-- At order k the first possible hop survives with the kth power of the
normalized derivative of the antiparallel weight. -/
theorem transferCoeff_front {N k : ℕ} (q : ℂ) (hq : q ^ 2 - 1 ≠ 0) (room : k + 2 ≤ N) :
    transferCoeff q N k (oneFlip ⟨0, by omega⟩) (oneFlip ⟨k, by omega⟩) =
      (2 * q / (q ^ 2 - 1)) ^ k := by
  change (normalizedPolynomial q N _ _).coeff k = _
  rw [normalized_oneFlip_front q hq room, Polynomial.coeff_X_pow_mul']
  let a := q ^ 2 - 1
  suffices (a ^ N)⁻¹ * a ^ 2 * (q * 2) ^ k * a ^ (N - 2 - k) = (2 * q / a) ^ k by
    simpa [a, exchangePoly, parallelPoly, Polynomial.coeff_zero_eq_eval_zero] using this
  have ne : a ≠ 0 := hq
  rw [div_pow, eq_div_iff (pow_ne_zero _ ne), ← div_eq_inv_mul, div_mul_eq_mul_div,
    div_mul_eq_mul_div, div_mul_eq_mul_div, eq_comm, eq_div_iff (pow_ne_zero _ ne)]
  rw [show a ^ N = a ^ 2 * a ^ (N - 2 - k) * a ^ k by
    rw [← pow_add, ← pow_add]; congr 1; omega]
  ring

/-- A nonzero nondegenerate six-vertex transfer coefficient cannot have range
at most k when both arcs between the flipped spins have length at least k. -/
theorem transferCoeff_not_mem_range {N k : ℕ} (q : ℂ) (nonzero : q ≠ 0) (hq : q ^ 2 - 1 ≠ 0)
    (pos : 0 < k) (room : k + 2 ≤ N) (size : 2 * k ≤ N) :
    transferCoeff q N k ∉ Chain.rangeLE Spin .periodic N k := by
  intro localQ
  let j : Fin N := ⟨k, by omega⟩
  have zero := XXX.oneFlip_entry_zero_of_local (⟨0, by omega⟩ : Fin N) j
    (show 0 < k from pos) (show k ≤ k - 0 by omega) (show k ≤ N - (k - 0) by omega) localQ
  rw [transferCoeff_front q hq room] at zero
  exact pow_ne_zero k (div_ne_zero (mul_ne_zero (by norm_num) nonzero) hq) zero

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField
