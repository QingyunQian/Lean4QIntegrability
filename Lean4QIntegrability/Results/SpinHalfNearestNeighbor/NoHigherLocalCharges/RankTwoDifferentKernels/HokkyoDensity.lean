module

public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas

/-! On a periodic chain, attaching the whole local field to the first site of its directed bond
counts it exactly once. Removing that one-site term leaves the strict Pauli exchange. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis bondDensity bondDensity_isHermitian periodic)
open XXZAxialField (fieldVector zeeman firstSite)

/-- A Hermitian bond density with the field on its first site. -/
noncomputable def hokkyoDensity (p : Parameters) : Op (Fin 2) (Fin 2) :=
  bondDensity p + firstSite (zeeman (fieldVector p))

/-- The oriented sum of this density reproduces the model Hamiltonian, including both
oriented bonds on the two-site ring. -/
theorem hokkyoDensity_isBondDensity (p : Parameters) :
    ReshetikhinCondition.IsBondDensity (periodic.family p) (hokkyoDensity p) := by
  constructor
  · apply (bondDensity_isHermitian p).add
    rw [XXZAxialField.firstSite_zeeman, Matrix.IsHermitian, Matrix.conjTranspose_sum]
    apply Finset.sum_congr rfl
    intro i _
    have herm : (XXZAxialField.pair (axis i) .I).IsHermitian := PauliString.toOp_isHermitian _
    rw [Matrix.conjTranspose_smul, herm.eq, fieldVector, Complex.star_def, Complex.conj_ofReal]
  · intro N _ hN
    change Chain.translationSum .periodic hN (hokkyoDensity p) =
      Lean4QIntegrability.SpinHalfNearestNeighbor.hamiltonian .periodic p N
    rw [XXZAxialField.hamiltonian_eq p hN, ← XYZZeroField.bondDensity_eq]
    simp only [hokkyoDensity, Chain.translationSum, Boundary.starts, Op.embed_add,
      XXZAxialField.embed_firstSite (by omega : 1 ≤ N) hN, Finset.sum_add_distrib]

/-- Every two-letter exchange word is Hilbert–Schmidt orthogonal to the one-local space.
Consequently the strict part is exactly the original exchange for any real field. -/
theorem hokkyoDensity_isStrictPart (p : Parameters) :
    HokkyoNonintegrability.IsStrictPart (hokkyoDensity p) (bondDensity p) := by
  constructor
  · rw [hokkyoDensity, add_sub_cancel_left]
    exact Chain.embed_shift_mem_rangeLE (by decide : 1 ≤ 2) le_rfl (Finset.mem_univ 0) _
  · intro Y low
    have orth (a b : Fin 3) : (Y.conjTranspose * (PauliWord.matrix ![axis a, axis b])).trace = 0 := by
      let w : PauliWord 2 := ![axis a, axis b]
      have full : ∀ i, w i ≠ .I := XYZZeroField.pair_full a b
      have far : ¬ w.Within 1 := by
        rintro (hid | ⟨s, inside⟩)
        · exact full 0 (hid 0)
        · obtain ⟨d, hd, left⟩ := inside 0 (full 0)
          obtain ⟨e, he, right⟩ := inside 1 (full 1)
          obtain rfl : d = 0 := by omega
          obtain rfl : e = 0 := by omega
          exact (by decide : (0 : Fin 2) ≠ 1) (left.trans right.symm)
      have h := PauliWord.coeff_eq_zero_of_not_within low w far
      have tr : (w.matrix * Y).trace = 0 := by simpa [PauliWord.coeff, div_eq_zero_iff] using h
      have herm : w.matrix.conjTranspose = w.matrix := PauliString.toOp_isHermitian w
      simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, herm, star_zero] using
        congrArg star tr
    unfold HokkyoNonintegrability.Orthogonal bondDensity
    change (Y.conjTranspose * ∑ a, ∑ b, (p.J a b : ℂ) • (PauliWord.matrix ![axis a, axis b])).trace = 0
    simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, orth,
      smul_zero, Finset.sum_const_zero]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
