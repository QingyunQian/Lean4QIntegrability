module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Gap
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.PhysicalRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients

/-! A one-site field can rotate a Pauli letter on a triple. It has zero
commutator coefficient on any word with identity in the middle of that triple. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Chain (offset)
open Lean4QIntegrability.SpinHalfNearestNeighbor (axis)
open XYZZeroField
open ReshetikhinCondition (leftBond rightBond)
open Results.XXZ.NoHigherLocalCharges.ZeroField (word)
open PlanarInPlane (field_response one_site_letters)

private theorem supported_on_ends {N : ℕ} (size : 3 ≤ N) (s k : Fin N) {w : PauliWord 3}
    (middle : w 1 = .I) (nz : placed s w k ≠ .I) :
    k = s ∨ k = offset s 2 := by
  classical
  by_cases hit : ∃ d : Fin 3, offset s d.val = k
  · obtain ⟨d, rfl⟩ := hit
    fin_cases d
    · simp
    · exact False.elim (nz ((placed_at s w size 1).trans middle))
    · exact Or.inr rfl
  · exact False.elim (nz (placed_miss s w k (fun d eq => hit ⟨d, eq.symm⟩)))

private theorem field_triple {N : ℕ} (size : 3 ≤ N) (s j t : Fin N) (i k : Fin 3)
    (f : Pauli) (a e d : Fin 3) :
    (placed s (gap i k)).coeff
      ⁅(placed j ![f]).matrix, (placed t ![axis a, axis e, axis d]).matrix⁆ = 0 := by
  classical
  let w := placed s (gap i k)
  change w.coeff _ = _
  rw [Ring.lie_def, PauliWord.response_eq, field_response]
  by_cases inactive : w j = .I
  · rw [inactive]
    cases f <;> simp [Pauli.phase]
  · have middle : gap i k 1 = .I := rfl
    have supp (v : Fin N) (nz : w.combine (placed j ![f]) v ≠ .I) :
        v = s ∨ v = offset s 2 := by
      apply supported_on_ends size s v middle
      change w v ≠ .I
      intro absent
      have off : v ≠ j := fun eq => inactive (eq ▸ absent)
      apply nz
      change (w v).combine (placed j ![f] v) = .I
      rw [absent, one_site_letters, ite_eq_right off]
      rfl
    have distinct : w.combine (placed j ![f]) ≠
        placed t ![axis a, axis e, axis d] := by
      intro eq
      have on (m : Fin 3) : offset t m.val = s ∨ offset t m.val = offset s 2 := by
        apply supp
        rw [eq, placed_at t _ size m]
        exact XYZZeroField.triple_full a e d m
      have apart (u v : Fin 3) (ne : u ≠ v) : offset t u.val ≠ offset t v.val := by
        intro h
        exact ne (Fin.ext ((offset_injective t (by omega) (by omega)).mp h))
      have h01 := apart 0 1 (by decide)
      have h02 := apart 0 2 (by decide)
      have h12 := apart 1 2 (by decide)
      rcases on 0 with h|h <;> rcases on 1 with q|q <;> rcases on 2 with z|z <;> grind
    rw [PauliWord.coeff_matrix, ite_eq_right distinct, mul_zero]

attribute [local instance] LieRing.ofAssociativeRing

/-- At every start of the ring the commutator of a uniform one-site field with
the exchange boost has no coefficient on the two outer spins. -/
public theorem field_boost_gap {N : ℕ} (size : 6 ≤ N) (β : Fin 3 → ℂ)
    (A : Matrix (Fin 3) (Fin 3) ℂ) (s : Fin N) (i j : Fin 3) :
    (placed s (gap i j)).coeff
      ⁅Chain.translationSum .periodic (show 1 ≤ N by omega) (XXZAxialField.zeeman β),
       Chain.translationSum .periodic (show 3 ≤ N by omega)
         ⁅leftBond (exchange A), rightBond (exchange A)⁆⁆ = 0 := by
  simp only [XXZAxialField.zeeman, bond_commutator, word, translationSum_sum, translationSum_smul,
    translationSum_word, sum_lie, lie_sum, smul_lie, lie_smul, PauliWord.coeff_sum,
    PauliWord.coeff_smul, field_triple (by omega : 3 ≤ N), mul_zero, Finset.sum_const_zero]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
