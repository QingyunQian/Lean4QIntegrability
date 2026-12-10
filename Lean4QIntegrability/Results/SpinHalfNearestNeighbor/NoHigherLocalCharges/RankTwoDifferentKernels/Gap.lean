module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Bonds
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Commutator
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.Cofactor
import Lean4QIntegrability.Knowledge.Pauli.Locality

/-! Detect the two outer spins of a three-site operator in the Pauli basis.
Terms supported on either adjacent bond have zero coefficient at this word,
even for a general two-site correction. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor (axis Parameters rankTwoDifferentKernels)
open XYZZeroField
open ChiralFullRankAxial (separated double_commutator)
open ReshetikhinCondition (leftBond rightBond LocalIdentity)
open Results.XXZ.NoHigherLocalCharges.ZeroField (word leftBond_smul rightBond_smul)

/-- A Pauli word supported on the two outer spins. -/
@[expose] public def gap (i j : Fin 3) : PauliWord 3 := ![axis i, .I, axis j]

private theorem gap_eq_iff (i j k l : Fin 3) : gap i j = gap k l ↔ i = k ∧ j = l := by
  constructor
  · intro h
    exact ⟨axis_injective (congrFun h 0), axis_injective (congrFun h 2)⟩
  · rintro ⟨rfl, rfl⟩
    rfl

private theorem coeff_separated (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (gap i j).coeff (separated A) = A i j := by
  classical
  unfold separated
  simp only [PauliWord.coeff_sum, PauliWord.coeff_smul, word, PauliWord.coeff_matrix]
  change ∑ k, ∑ l, A k l * (if gap i j = gap k l then 1 else 0) = A i j
  fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, gap_eq_iff]

/-- Neither adjacent two-site operator has a coefficient on both outer spins. -/
public theorem adjacent_coeff_zero (K : Op (Fin 2) (Fin 2)) (i j : Fin 3) :
    (gap i j).coeff (leftBond K) = 0 ∧ (gap i j).coeff (rightBond K) = 0 := by
  have mem : K ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 2)) := by
    rw [PauliWord.span_all]
    exact Submodule.mem_top
  induction mem using Submodule.span_induction with
  | mem K h =>
    obtain ⟨w, rfl⟩ := h
    have hw : w = ![w 0, w 1] := by funext a; fin_cases a <;> rfl
    rw [show w.matrix = PauliWord.matrix ![w 0, w 1] from congrArg PauliWord.matrix hw,
      leftBond_pair, rightBond_pair]
    have left : gap i j ≠ ![w 0, w 1, .I] := fun eq => axis_ne_I j (congrFun eq 2)
    have right : gap i j ≠ ![.I, w 0, w 1] := fun eq => axis_ne_I i (congrFun eq 0)
    simp [word, left, right]
  | zero => simp [leftBond, rightBond]
  | add A B _ _ ha hb =>
    simpa [leftBond, rightBond, Op.embed_add] using
      And.intro (congrArg₂ (· + ·) ha.1 hb.1) (congrArg₂ (· + ·) ha.2 hb.2)
  | smul c A _ ha => simp [leftBond_smul, rightBond_smul, ha]

private theorem adjugate_commutator (A : Matrix (Fin 3) (Fin 3) ℂ) :
    A * (A.transpose * A.transpose - A.trace • A.transpose) -
      (A.transpose * A.transpose - A.trace • A.transpose) * A =
    A * A.adjugate.transpose - A.adjugate.transpose * A := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_three, Matrix.mul_apply,
    Matrix.trace, Fin.sum_univ_three] <;> ring

/-- The gap coefficient of the nearest-neighbor exchange double commutator is
eight times the corresponding entry of the commutator with its cofactor matrix. -/
public theorem gap_coefficient (A : Matrix (Fin 3) (Fin 3) ℂ) (i j : Fin 3) :
    (gap i j).coeff ⁅leftBond (exchange A) + rightBond (exchange A),
      ⁅leftBond (exchange A), rightBond (exchange A)⁆⁆ =
      8 * (A * A.adjugate.transpose - A.adjugate.transpose * A) i j := by
  rw [double_commutator, adjugate_commutator]
  simp [coeff_separated, (adjacent_coeff_zero _ i j).1, (adjacent_coeff_zero _ i j).2]

private theorem cast_cofactor_commutator (p : Parameters) :
    couplings p * (couplings p).adjugate.transpose - (couplings p).adjugate.transpose * couplings p =
    Complex.ofRealHom.mapMatrix (p.J * p.J.adjugate.transpose - p.J.adjugate.transpose * p.J) := by
  have adj : (couplings p).adjugate.transpose = Complex.ofRealHom.mapMatrix p.J.adjugate.transpose :=
    congrArg Matrix.transpose (Complex.ofRealHom.map_adjugate p.J).symm
  rw [adj, map_sub, map_mul, map_mul]
  rfl

/-- Noncommutation with the cofactor forces a nonzero three-site gap coefficient. -/
public theorem exists_gap_of_cofactor {p : Parameters} (obstruction : ¬ Commute p.J p.J.adjugate.transpose) :
    ∃ i j, (gap i j).coeff
      ⁅leftBond (exchange (couplings p)) + rightBond (exchange (couplings p)),
        ⁅leftBond (exchange (couplings p)), rightBond (exchange (couplings p))⁆⁆ ≠ 0 := by
  by_contra! h
  apply obstruction
  ext i j
  have zero := h i j
  rw [gap_coefficient, cast_cofactor_commutator] at zero
  have entry := (mul_eq_zero.mp zero).resolve_left (by norm_num)
  exact sub_eq_zero.mp (Complex.ofReal_eq_zero.mp entry)

/-- Different null lines force a nonzero outer-spin coefficient of the exchange
double commutator, independently of the field vector. -/
public theorem exists_gap {p : Parameters} (hp : rankTwoDifferentKernels p) :
    ∃ i j, (gap i j).coeff
      ⁅leftBond (exchange (couplings p)) + rightBond (exchange (couplings p)),
        ⁅leftBond (exchange (couplings p)), rightBond (exchange (couplings p))⁆⁆ ≠ 0 := by
  exact exists_gap_of_cofactor (not_commute_cofactor hp)

/-- No two-site telescoping witness can cancel the gap coefficient. This tests
the exchange density itself, with no restriction on the proposed witness K. -/
public theorem no_exchange_localIdentity {p : Parameters} (hp : rankTwoDifferentKernels p)
    (K : Op (Fin 2) (Fin 2)) : ¬ LocalIdentity (exchange (couplings p)) K := by
  intro identity
  obtain ⟨i, j, ne⟩ := exists_gap hp
  apply ne
  rw [show ⁅leftBond (exchange (couplings p)) + rightBond (exchange (couplings p)),
    ⁅leftBond (exchange (couplings p)), rightBond (exchange (couplings p))⁆⁆ =
      rightBond K - leftBond K from identity, PauliWord.coeff_sub,
    (adjacent_coeff_zero K i j).1, (adjacent_coeff_zero K i j).2, sub_zero]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
