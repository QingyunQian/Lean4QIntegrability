module

public import Lean4QIntegrability.Core.Blockade.BridgeProbe
public import Lean4QIntegrability.Core.Blockade.HSFiber
public import Lean4QIntegrability.Core.Blockade.Tiling

/-! # A finite-ring lower bound from separated one-site commutators

A second commutator transfers the one-site derivation to the test vector.
Different complete, separated windows yield orthogonal tests, so their
overlap with the global sum gives a lower bound proportional to the
number of windows. No factorization of the physical trace is used. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

open Matrix Physical Chain
open scoped InnerProductSpace

variable {m L : ℕ}

private theorem orthogonal_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {n : ℕ} (hn : 0 < n) (x : E) (z : Fin n → E) {a b : ℝ}
    (ha : 0 ≤ a) (cross : ∀ i, a ≤ (⟪z i, x⟫_ℂ).re)
    (upper : ∀ i, ‖z i‖ ^ 2 ≤ b) (orth : ∀ i j, i ≠ j → ⟪z i, z j⟫_ℂ = 0) :
    n * a ^ 2 ≤ b * ‖x‖ ^ 2 := by
  have pos : (0 : ℝ) < n := by exact_mod_cast hn
  have lower : n * a ≤ ‖∑ i, z i‖ * ‖x‖ := by
    refine le_trans ?_ ((Complex.re_le_norm _).trans (norm_inner_le_norm (𝕜 := ℂ) _ _))
    rw [sum_inner, Complex.re_sum]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => cross i)
  have size : ‖∑ i, z i‖ ^ 2 ≤ n * b := by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), sum_inner, map_sum]
    have diagonal (i) : ⟪z i, ∑ j, z j⟫_ℂ = ⟪z i, z i⟫_ℂ := by
      rw [inner_sum, Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
      exact fun j _ ji => orth i j ji.symm
    simp only [diagonal, inner_self_eq_norm_sq]
    simpa using (Finset.sum_le_sum (s := Finset.univ) fun i _ => upper i)
  have bound := pow_le_pow_left₀ (mul_nonneg pos.le ha) lower 2
  rw [mul_pow, mul_pow] at bound
  apply le_of_mul_le_mul_left _ pos
  rw [← mul_assoc, ← sq, ← mul_assoc]
  exact bound.trans (mul_le_mul_of_nonneg_right size (sq_nonneg _))

/-- Move a commutator to the other argument of the normalized
Hilbert–Schmidt pairing, taking the adjoint of its generator. -/
theorem hsVector_lie_adjoint (A Y X : Phys .periodic L) :
    ⟪hsVector ⁅star A, Y⁆, hsVector X⟫_ℂ = ⟪hsVector Y, hsVector ⁅A, X⁆⟫_ℂ := by
  rw [inner_hsVector, inner_hsVector, normalizedTrace, normalizedTrace, Ring.lie_def,
    Ring.lie_def, star_eq_conjTranspose, conjTranspose_sub, conjTranspose_mul,
    conjTranspose_mul, conjTranspose_conjTranspose, Matrix.sub_mul, Matrix.mul_sub,
    trace_sub, trace_sub, Matrix.mul_assoc, Matrix.mul_assoc, trace_mul_comm A (Yᴴ * X),
    Matrix.mul_assoc]

private theorem lie_centered (A X : Phys .periodic L) : ⁅A, centered X⁆ = ⁅A, X⁆ := by
  rw [centered, Ring.lie_def, Ring.lie_def, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
  abel

private theorem distinct_probe {n : ℕ} (h : n ≤ L)
    {j k : Fin (L / (n + 1))} (diff : j ≠ k) (r s : Fin n) :
    shift (offset (Tiling.mark j) 1) h r ≠ offset (offset (Tiling.mark k) 1) s.val := by
  have atSite (a : Fin (L / (n + 1))) (b : Fin n) :
      offset (offset (Tiling.mark a) 1) b.val = Tiling.site a b := by
    apply Fin.ext
    change _ = (offset (Tiling.mark a) (b.val + 1)).val
    simp [Nat.mod_add_mod, Nat.add_assoc, Nat.add_comm 1 b.val]
  rw [shift_apply, atSite, atSite]
  exact (Tiling.separated diff r s).1

/-- With `Y` the local commutator and `Z` its second commutator with
the adjoint probe, every complete separated window contributes one
copy of the lower estimate. The inequality is valid for arbitrary
complex probe and density matrices. -/
theorem hsSquared_bridgeSum_lower (A : Op (Fin 2) (Fin 1)) (D : BridgeOperator m)
    (h : 2 * m + 6 ≤ L) {a b : ℝ} (ha : 0 ≤ a)
    (lower : ∀ i : Fin L, a ≤ hsSquared (bridgeRegion (by omega : 2 * m + 3 + 2 ≤ L) i
      ⁅bridgeProbe m A, bridgePanel D⁆))
    (upper : ∀ i : Fin L, hsSquared (bridgeRegion (by omega : 2 * m + 3 + 2 ≤ L) i
      ⁅star (bridgeProbe m A), ⁅bridgeProbe m A, bridgePanel D⁆⁆) ≤ b) :
    ((L / (2 * m + 6) : ℕ) : ℝ) * a ^ 2 ≤ b * hsSquared (centered
      (∑ j : Fin L, bridgeRegion (by omega : m + 2 ≤ L) j D)) := by
  let X := ∑ j : Fin L, bridgeRegion (by omega : m + 2 ≤ L) j D
  let Y := ⁅bridgeProbe m A, bridgePanel D⁆
  let Z := ⁅star (bridgeProbe m A), Y⁆
  have fit : 2 * m + 5 ≤ L := by omega
  let start (k : Fin (L / (2 * m + 6))) := offset (Tiling.mark (m := 2 * m + 5) k) 1
  let probe (i : Fin L) := siteProbe A (offset i (m + 2))
  let y (i : Fin L) := bridgeRegion (m := 2 * m + 3) fit i Y
  let z (i : Fin L) := bridgeRegion (m := 2 * m + 3) fit i Z
  have test (i : Fin L) : z i = ⁅star (probe i), y i⁆ := by
    change bridgeRegionHom (m := 2 * m + 3) fit i ⁅star (bridgeProbe m A), Y⁆ = _
    rw [Ring.lie_def, map_sub, map_mul, map_mul, map_star, bridgeRegionHom_apply,
      bridgeRegion_probe]
    rfl
  have pair (i : Fin L) : ⁅probe i, X⁆ = y i := siteProbe_lie_bridgeSum A D fit i
  rw [← norm_hsVector_sq]
  refine orthogonal_bound (Nat.div_pos h (by omega)) (hsVector (centered X))
    (fun k => hsVector (z (start k))) ha ?_ ?_ ?_
  · intro k
    rw [test, hsVector_lie_adjoint, lie_centered, pair, inner_hsVector]
    exact lower (start k)
  · intro k
    rw [norm_hsVector_sq]
    exact upper (start k)
  intro j k diff
  have out : Commute (z (start k)) (probe (start j)) := by
    refine bridgeRegion_commute_siteProbe A Z fit _ _ (fun r => ?_)
    exact distinct_probe fit diff.symm r ⟨m + 2, by omega⟩
  rw [test (start j), hsVector_lie_adjoint, out.symm.lie_eq, hsVector_zero, inner_zero_right]

end
end Lean4QIntegrability.Blockade
