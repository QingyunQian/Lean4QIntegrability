module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.CanonicalRows
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OrientedFrame
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-! A right-handed frame aligned with a common null line and the in-plane
component of the field. The exchange may be nonsymmetric. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters rank_three_iff_det_ne_zero rank_le_one_iff_minors)
open Matrix

/-- The nonzero planar minor follows directly from rank two when the last
row and column vanish. No eigenvalue or symmetry assumptions are needed. -/
private theorem planar_minor {A : Matrix (Fin 3) (Fin 3) ℝ} (rank : A.rank = 2)
    (lastRow : ∀ i, A 2 i = 0) (lastCol : ∀ i, A i 2 = 0) :
    A 0 0 * A 1 1 ≠ A 0 1 * A 1 0 := by
  intro eq
  have le : A.rank ≤ 1 := by
    apply rank_le_one_iff_minors.mpr
    intro i j k l
    fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
      first | (solve | simp [lastRow, lastCol, mul_comm]) |
        (simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue];
         first | linear_combination eq | linear_combination -eq)
  omega

/-- The physical common-null-line rank-two hypotheses imply the canonical
exchange and field used by the Pauli proofs. The first field component is
strictly positive by construction. -/
theorem rank_two_canonical_frame (p : Parameters) (rank : p.J.rank = 2)
    (common : ∀ v, p.J.mulVec v = 0 ↔ p.J.transpose.mulVec v = 0) (field : p.J.mulVec p.b ≠ 0) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (B : Blockˣ),
      O.transpose * O = 1 ∧ O.col 1 = crossProduct (O.col 2) (O.col 0) ∧
      (O.transpose * p.J * O).map Complex.ofReal = padPlane B ∧
      O.transpose.mulVec p.b 1 = 0 ∧ O.transpose.mulVec p.b 0 ≠ 0 := by
  have det : p.J.det = 0 := by
    by_contra ne
    have := rank_three_iff_det_ne_zero.mpr ne
    omega
  obtain ⟨u, hu, ju⟩ := (Matrix.exists_mulVec_eq_zero_iff.mpr det)
  have out (t : ℝ) : p.b ≠ t • u := by
    intro e
    apply field
    simp [e, Matrix.mulVec_smul, ju]
  obtain ⟨O, r, hr, ur, orth, hand, by0, bx⟩ := SpinFrame.field_frame_of_line u p.b hu out
  have jz : p.J.mulVec (O.col 2) = 0 := by
    rw [ur, Matrix.mulVec_smul] at ju
    exact (smul_eq_zero.mp ju).resolve_left hr.ne'
  have jtz := (common _).mp jz
  let A := O.transpose * p.J * O
  have atEntry (i j : Fin 3) : A i j = dotProduct (O.col i) (p.J.mulVec (O.col j)) := by
    dsimp only [A]
    rw [Matrix.mul_assoc]
    rfl
  have lastCol (i : Fin 3) : A i 2 = 0 := by simp [atEntry, jz]
  have lastRow (i : Fin 3) : A 2 i = 0 := by
    rw [atEntry, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, jtz, zero_dotProduct]
  have nonzero : O.det ≠ 0 := by
    intro z
    have e := congrArg Matrix.det orth
    simp [Matrix.det_mul, z] at e
  have rankA : A.rank = 2 := by
    rw [show A = O.transpose * p.J * O from rfl, Matrix.rank_mul_eq_left_of_det_ne_zero O _ nonzero,
      Matrix.rank_mul_eq_right_of_det_ne_zero O.transpose _ (by simpa using nonzero), rank]
  let C : Block := !![(A 0 0 : ℂ), (A 0 1 : ℂ); (A 1 0 : ℂ), (A 1 1 : ℂ)]
  have cdet : C.det ≠ 0 := by
    rw [Matrix.det_fin_two, sub_ne_zero]
    change (A 0 0 : ℂ) * (A 1 1 : ℂ) ≠ (A 0 1 : ℂ) * (A 1 0 : ℂ)
    exact_mod_cast planar_minor rankA lastRow lastCol
  have uc : IsUnit C := (Matrix.isUnit_iff_isUnit_det C).mpr (isUnit_iff_ne_zero.mpr cdet)
  refine ⟨O, uc.unit, orth, hand, ?_, by0, bx.ne'⟩
  rw [uc.unit_spec]
  change A.map Complex.ofReal = padPlane C
  ext i j
  fin_cases i <;> fin_cases j <;> simp [C, padPlane, lastRow, lastCol]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
