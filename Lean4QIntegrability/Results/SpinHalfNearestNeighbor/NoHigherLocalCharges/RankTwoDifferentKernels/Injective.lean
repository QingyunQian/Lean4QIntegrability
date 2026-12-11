module

public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXZAxialField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Mathlib.LinearAlgebra.CrossProduct

/-! A rank-two or rank-three exchange detects every traceless matrix acting at
either endpoint of the bond. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor XYZZeroField
open XXZAxialField (pair pair_mul exchange_eq_pairs)

private abbrev V := Fin 3 → ℂ
private abbrev M := Matrix (Fin 3) (Fin 3) ℂ

private noncomputable def spin (x : V) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ a, x a • (axis a).matrix

private theorem pauli_expansion (X : Matrix (Fin 2) (Fin 2) ℂ) (trace : X.trace = 0) :
    ∃ x : V, X = spin x := by
  refine ⟨![(X 0 1 + X 1 0) / 2, Complex.I * (X 0 1 - X 1 0) / 2, X 0 0], ?_⟩
  have tr : X 0 0 + X 1 1 = 0 := by simpa [Matrix.trace, Fin.sum_univ_two] using trace
  ext i j
  fin_cases i <;> fin_cases j <;> simp [spin, Fin.sum_univ_three, axis, Pauli.matrix] <;>
    ring_nf <;> try simp only [Complex.I_sq]
  all_goals first | ring | linear_combination tr

private theorem at_first (x : V) :
    Op.site (spin x) (0 : Fin 2) = ∑ a, x a • pair (axis a) .I := by
  ext s t
  simp [Op.site, spin, pair, PauliWord.matrix, PauliString.toOp, Fin.prod_univ_two,
    Fin.sum_univ_three, Pauli.matrix, add_mul, mul_assoc]

private theorem at_second (x : V) :
    Op.site (spin x) (1 : Fin 2) = ∑ a, x a • pair .I (axis a) := by
  ext s t
  simp [Op.site, spin, pair, PauliWord.matrix, PauliString.toOp, Fin.prod_univ_two,
    Fin.sum_univ_three, Pauli.matrix, mul_add, mul_left_comm]

private def torqueAt (first : Bool) (x : V) (A : M) : M :=
  fun i j => if first then cross x (A.col j) i else cross x (A i) j

private theorem site_commutator (first : Bool) (x : V) (A : M) :
    ⁅Op.site (spin x) (if first then (0 : Fin 2) else 1), exchange A⁆ =
      (2 * Complex.I) • exchange (torqueAt first x A) := by
  cases first <;>
    simp only [Bool.false_eq_true, ite_false, ite_true, at_first, at_second, exchange_eq_pairs,
      Fin.sum_univ_three, axis_zero, axis_one, axis_two, torqueAt, cross, Matrix.col_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons] <;>
    simp only [Ring.lie_def, mul_add, add_mul, smul_mul_assoc, mul_smul_comm, pair_mul,
      Pauli.phase, Pauli.combine] <;> module

private theorem coefficients_zero {A : M} (h : (2 * Complex.I) • exchange A = 0) : A = 0 := by
  have zero := (smul_eq_zero.mp h).resolve_left (by simp)
  ext i j
  have term := congrArg (PauliWord.coeff (![axis i, axis j] : PauliWord 2)) zero
  simpa [exchange, axis_injective.eq_iff, ite_and, Finset.sum_ite_irrel] using term

private theorem cross_rows_detect {B : Matrix (Fin 3) (Fin 3) ℝ} (rank : 2 ≤ B.rank)
    (x : V) (vanish : ∀ i, crossProduct x (B.map Complex.ofReal i) = 0) : x = 0 := by
  by_contra xnz
  have line (i : Fin 3) : ∃ t : ℂ, t • x = B.map Complex.ofReal i := by
    have dep := mt crossProduct_ne_zero_iff_linearIndependent.mpr (not_ne_iff.mpr (vanish i))
    simpa [LinearIndependent.pair_iff' xnz] using dep
  have low : B.rank ≤ 1 := by
    apply rank_le_one_iff_minors.mpr
    intro i j k l
    apply Complex.ofReal_injective
    obtain ⟨r, hr⟩ := line i
    obtain ⟨s, hs⟩ := line j
    simp only [Complex.ofReal_mul]
    change B.map Complex.ofReal i k * B.map Complex.ofReal j l =
      B.map Complex.ofReal i l * B.map Complex.ofReal j k
    rw [← hr, ← hs]
    simp [mul_comm, mul_left_comm]
  omega

/-- At each endpoint, a traceless complex matrix that commutes with the
interaction lies in the centralizer of two independent Pauli directions. -/
public theorem injectiveInteraction_of_rank {p : Parameters} (rank : 2 ≤ p.J.rank) :
    HokkyoNonintegrability.InjectiveInteraction (bondDensity p) := by
  intro X trace
  obtain ⟨x, rfl⟩ := pauli_expansion X trace
  have detect (first : Bool) (comm : Commute (bondDensity p) (Op.site (spin x)
      (if first then (0 : Fin 2) else 1))) : torqueAt first x (couplings p) = 0 := by
    have zero := commute_iff_lie_eq.mp comm.symm
    rw [bondDensity_eq, site_commutator] at zero
    exact coefficients_zero zero
  constructor
  · intro comm
    have zero := detect true comm
    have xz := cross_rows_detect (B := p.J.transpose) (by simpa using rank) x (fun j =>
      funext fun i => congrArg (fun A : M => A i j) zero)
    simp [xz, spin]
  · intro comm
    have zero := detect false comm
    have xz := cross_rows_detect rank x (fun i =>
      funext fun j => congrArg (fun A : M => A i j) zero)
    simp [xz, spin]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
