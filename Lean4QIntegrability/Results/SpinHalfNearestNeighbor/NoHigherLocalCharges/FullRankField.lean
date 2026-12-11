module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralNonnormal
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Torque
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralFullRankAxial.Bonds
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.BondRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYNormalField.Field
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.BoostSlices
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.WindowCoefficient

/-! A uniform field rotating an invertible exchange obstructs a three-site charge.
The two-site correction may vary freely from bond to bond. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.FullRankField

open Lean4QIntegrability.SpinHalfNearestNeighbor
open PlanarInPlane XYZZeroField RankTwoDifferentKernels
open XXZAxialField (fieldVector torque zeeman)
open ReshetikhinCondition (leftBond rightBond)
open Results.XXZ.NoHigherLocalCharges.ZeroField (translationSum_lie_bonds embed_lie embed_leftBond
  embed_rightBond next next_apply word commute_translationSum_lie_bonds)
open Chain (shift offset)

attribute [local instance] LieRing.ofAssociativeRing

private abbrev M := Matrix (Fin 3) (Fin 3) ℂ

/-- Acting with the total field on the boost rotates each of its two bond factors. -/
private theorem field_lie_boost {N : ℕ} (size : 3 ≤ N) (p : Parameters) :
    let A := couplings p
    let T := Matrix.of (torque (fieldVector p) A)
    ⁅Chain.translationSum .periodic (by omega : 1 ≤ N) (zeeman (fieldVector p)), exchangeBoost p size⁆ =
      (2 * Complex.I) • Chain.translationSum .periodic size
        (⁅leftBond (exchange T), rightBond (exchange A)⁆ +
         ⁅leftBond (exchange A), rightBond (exchange T)⁆) := by
  intro A T
  have two : 2 ≤ N := by omega
  let F := Chain.translationSum .periodic (by omega : 1 ≤ N) (zeeman (fieldVector p))
  let bond (B : M) (j : Fin N) := Op.embed (shift j two) (exchange B)
  have rotate (j : Fin N) : ⁅F, bond A j⁆ = (2 * Complex.I) • bond T j := by
    rw [XYNormalField.field_lie_bond two j, XXZAxialField.zeeman_commutator, Op.embed_smul]
    rfl
  rw [exchangeBoost, bondDensity_eq, translationSum_lie_bonds two size, lie_sum]
  simp only [Chain.translationSum, Boundary.starts, Finset.smul_sum, Op.embed_add, embed_lie,
    embed_leftBond two size, embed_rightBond two size, ← next_apply]
  apply Finset.sum_congr rfl
  intro j _
  change ⁅F, ⁅bond A j, bond A (next N j)⁆⁆ = _
  rw [leibniz_lie, rotate, rotate, smul_lie, lie_smul, ← smul_add]

private theorem bond_coefficient (A B : M) (i e j : Fin 3) :
    PauliWord.coeff (![axis i, axis e, axis j] : PauliWord 3) ⁅leftBond (exchange A), rightBond (exchange B)⁆ =
      (2 * Complex.I) * triple A B i e j := by
  rw [bond_commutator]
  simp only [PauliWord.coeff_smul, PauliWord.coeff_sum, word, PauliWord.coeff_matrix, triple_eq_iff]
  simp [ite_and, mul_ite]

/-- At a normal exchange the exchange boost commutes with the exchange Hamiltonian,
so all three-letter coefficients of its commutator come from the field. -/
private theorem boost_coefficient {N : ℕ} (size : 6 ≤ N) (p : Parameters)
    (normal : Commute (couplings p) (couplings p).transpose) (s : Fin N) (i e j : Fin 3) :
    let A := couplings p
    let T := Matrix.of (torque (fieldVector p) A)
    (placed s (![axis i, axis e, axis j] : PauliWord 3)).coeff
      ⁅hamiltonian .periodic p N, exchangeBoost p (by omega)⁆ =
      (2 * Complex.I) * ((2 * Complex.I) * (triple T A i e j + triple A T i e j)) := by
  intro A T
  have comm : Commute (Chain.translationSum .periodic (by omega : 2 ≤ N) (exchange A))
      (exchangeBoost p (by omega)) :=
    commute_translationSum_lie_bonds (by omega) (ChiralFullRankAxial.normal_localIdentity normal)
  rw [XXZAxialField.hamiltonian_eq p (by omega), add_lie, comm.lie_eq, zero_add, field_lie_boost,
    PauliWord.coeff_smul, coeff_translationSum_window (m := 2) size s _ (axis_ne_I i) (axis_ne_I j),
    PauliWord.coeff_add, bond_coefficient, bond_coefficient, ← mul_add]

/-- The two neighboring correction tables differ by the same torque at every bond.
Summing around the ring forces this torque to vanish. -/
private theorem zero_of_periodic_increment {N : ℕ} (size : 0 < N) (Z : Fin N → M) (D : M)
    (step : ∀ s, Z s - D = Z (offset s 1) + D) : D = 0 := by
  ext i j
  change D i j = 0
  have sum : (∑ s, (Z s - D) i j) = ∑ s, (Z (offset s 1) + D) i j := Finset.sum_congr (s₁ := Finset.univ) rfl
    (fun s _ => congrArg (fun A : M => A i j) (step s))
  simp only [Matrix.sub_apply, Matrix.add_apply, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at sum
  have shiftSum := Equiv.sum_comp (next N) (fun s => Z s i j)
  simp only [next_apply] at shiftSum
  rw [shiftSum] at sum
  have nz : (N : ℂ) ≠ 0 := by exact_mod_cast size.ne'
  apply (mul_eq_zero.mp ?_).resolve_left nz
  linear_combination -sum / 2

private theorem scalar_zero_of_torque {N : ℕ} (size : 6 ≤ N) (p : Parameters)
    (det : (couplings p).det ≠ 0) (normal : Commute (couplings p) (couplings p).transpose)
    (nonzero : Matrix.of (torque (fieldVector p) (couplings p)) ≠ 0)
    (a : ℂ) {Y : Op (Fin 2) (Fin N)} (low : Y ∈ Chain.rangeLE (Fin 2) .periodic N 2)
    (comm : ⁅hamiltonian .periodic p N, a • exchangeBoost p (by omega) + Y⁆ ∈
      Chain.rangeLE (Fin 2) .periodic N 2) : a = 0 := by
  let A := couplings p
  let T := Matrix.of (torque (fieldVector p) A)
  let Z (s : Fin N) := endpointTable Y s []
  let D := (a * (2 * Complex.I)) • T
  have step (s : Fin N) : Z s - D = Z (offset s 1) + D := by
    obtain ⟨_, leftEq, rightEq⟩ := eq_smul_pair_of_det det (Z s - D) (Z (offset s 1) + D) (by
      intro i e j
      let v : PauliWord 3 := ![axis i, axis e, axis j]
      have far : ¬ OpenWithin v 2 := by
        intro near
        have := near 0 2 (axis_ne_I i) (axis_ne_I j)
        omega
      have source := coeff_placed_zero comm s v (by omega) far
      rw [lie_add, lie_smul, PauliWord.coeff_add, PauliWord.coeff_smul,
        show (placed s v).coeff _ = _ from boost_coefficient size p normal s i e j,
        show (placed s v).coeff _ = _ from pair_coefficient size p low s i e j] at source
      change a * (2 * Complex.I * (2 * Complex.I * (triple T A i e j + triple A T i e j))) +
        2 * Complex.I * (triple A (Z (offset s 1)) i e j - triple (Z s) A i e j) = 0 at source
      change triple (Z s - D) A i e j = triple A (Z (offset s 1) + D) i e j
      simp only [← cross_entry, D, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul,
        Matrix.mul_smul, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] at source ⊢
      apply mul_left_cancel₀ (show (2 * Complex.I : ℂ) ≠ 0 by norm_num)
      linear_combination -source)
    exact leftEq.trans rightEq.symm
  have killed := zero_of_periodic_increment (by omega) Z D step
  exact (mul_eq_zero.mp ((smul_eq_zero.mp killed).resolve_right nonzero)).resolve_right (by norm_num)

/-- A field with nonzero torque on an invertible exchange gives the three-site
Hokkyo obstruction at every ring length at least eight. -/
public theorem satisfies_of_torque {p : Parameters} (hd : p.J.det ≠ 0)
    (hn : Matrix.of (torque (fieldVector p) (couplings p)) ≠ 0) :
    HokkyoNonintegrability.Satisfies (periodic.family p) := by
  by_cases normal : p.J * p.J.transpose = p.J.transpose * p.J
  · have cn : Commute (couplings p) (couplings p).transpose := by
      ext i j
      have h := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℝ => B i j) normal
      simpa [couplings, Matrix.mul_apply, Fin.sum_univ_three] using congrArg Complex.ofReal h
    have det : (couplings p).det ≠ 0 := by
      change (Complex.ofRealHom.mapMatrix p.J).det ≠ 0
      rw [← Complex.ofRealHom.map_det]
      exact Complex.ofReal_ne_zero.mpr hd
    refine ⟨8, by decide, fun N _ size Q rangeQ comm => ?_⟩
    change Op (Fin 2) (Fin N) at Q
    change Q ∈ Chain.rangeLE (Fin 2) .periodic N 3 at rangeQ
    change ⁅hamiltonian .periodic p N, Q⁆ ∈ Chain.rangeLE (Fin 2) .periodic N 2 at comm
    obtain ⟨c, tables⟩ := physical_top_tables (n := 1) size (Or.inr hd) rangeQ
      (Chain.rangeLE_mono (by decide : 2 ≤ 3) comm)
    have residual := residual_two_of_tables (by omega) p rangeQ (c := c) (fun s u => tables s [u] rfl)
    let a := c / (2 * Complex.I)
    let B := exchangeBoost p (by omega : 3 ≤ N)
    have decomposition : a • B + (Q - a • B) = Q := by abel
    have zero := scalar_zero_of_torque (by omega) p det cn hn a residual (decomposition ▸ comm)
    change Q - a • B ∈ Chain.rangeLE (Fin 2) .periodic N 2 at residual
    change Q ∈ Chain.rangeLE (Fin 2) .periodic N 2
    simpa only [zero, zero_smul, sub_zero] using residual
  · exact ChiralNonnormal.satisfies hd normal

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.FullRankField
