module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TensorRows
public import Lean4QIntegrability.Criteria.HokkyoNonintegrability.Basic
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.Field
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.CommutatorRange
import Lean4QIntegrability.Knowledge.Pauli.RangeReduction
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.MarkedWindow
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Coefficients

/-! Glue neighboring two-site coefficient tables around the ring and remove the one-local
residual using Hilbert–Schmidt orthogonality. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis bondDensity periodic hamiltonian)
open Chain (offset)
open XYZZeroField (couplings exchange)
open PlanarInPlane (endpointTable)
open HokkyoNonintegrability (Orthogonal TwoLocalUnique)
open scoped ComplexOrder

attribute [local instance] LieRing.ofAssociativeRing

private theorem pair_table {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (a b : Fin 3) :
    endpointTable Q s [] a b = (placed s ![axis a, axis b]).coeff Q := by
  change (PlanarInPlane.placedList s [axis a, axis b]).coeff Q = _
  rw [← PlanarInPlane.placed_readList s [axis a, axis b] (show [axis a, axis b].length = 2 from rfl)]
  congr 2
  funext i
  fin_cases i <;> rfl

private theorem placed_sum_coeff {N m} (hm : 0 < m) (room : m < N) (s : Fin N)
    (u v : PauliWord m) (full : ∀ i, v i ≠ .I) :
    (placed s u).coeff (∑ j : Fin N, (placed j v).matrix) = if u = v then 1 else 0 := by
  classical
  have : NeZero N := ⟨by omega⟩
  have start {j : Fin N} (eq : placed s u = placed j v) : j = s := by
    have e : placed (0 : Fin N) u = placed (j - s) v := by
      funext i
      have at_i := congrFun eq (i + s)
      have norm : i + s - j = i - (j - s) := by abel
      simpa only [placed, sub_zero, add_sub_cancel_right, norm] using at_i
    have := Results.XXZ.NoHigherLocalCharges.ZeroField.placed_start_eq hm room (Fin.val_zero _) u full e
    exact sub_eq_zero.mp this
  rw [PauliWord.coeff_sum, Finset.sum_eq_single s]
  · rw [PauliWord.coeff_matrix]
    have iff : placed s u = placed s v ↔ u = v :=
      ⟨Results.XXZ.NoHigherLocalCharges.ZeroField.placed_inj room.le s, congrArg (placed s)⟩
    simp only [iff]
  · intro j _ ne
    rw [PauliWord.coeff_matrix, ite_eq_right (fun e => ne (start e))]
  · simp

private theorem exchange_table {N} (p : Parameters) (size : 6 ≤ N) (s : Fin N) :
    endpointTable (Chain.translationSum .periodic (by omega : 2 ≤ N) (bondDensity p)) s [] =
      couplings p := by
  ext a b
  rw [pair_table, XYZZeroField.bondDensity_eq, XYZZeroField.translationSum_exchange]
  simp only [PauliWord.coeff_sum, PauliWord.coeff_smul, placed_sum_coeff (by decide : 0 < 2)
    (by omega : 2 < N) s _ _ (XYZZeroField.pair_full _ _), XYZZeroField.pair_eq_iff]
  rw [Finset.sum_eq_single a, Finset.sum_eq_single b]
  · simp
  · intro j _ ne
    simp [ne.symm]
  · simp
  · intro i _ ne
    simp [ne.symm]
  · simp

private theorem strict_bond {N} (p : Parameters) (size : 6 ≤ N)
    {Y : Op (Fin 2) (Fin N)} (low : Y ∈ Chain.rangeLE (Fin 2) .periodic N 1) :
    Orthogonal Y (Chain.translationSum .periodic (by omega : 2 ≤ N) (bondDensity p)) := by
  have zero (s : Fin N) (a b : Fin 3) :
      (Y.conjTranspose * (placed s ![axis a, axis b]).matrix).trace = 0 := by
    let w := placed s ![axis a, axis b]
    have apart : ¬ OpenWithin (![axis a, axis b] : PauliWord 2) 1 :=
      fun h => absurd (h 0 1 (XYZZeroField.pair_full a b 0) (XYZZeroField.pair_full a b 1)) (by decide)
    have h : w.coeff Y = 0 := coeff_placed_zero low s _ (by omega) apart
    have htr : (w.matrix * Y).trace = 0 := by
      simpa [PauliWord.coeff, div_eq_zero_iff] using h
    have herm : w.matrix.conjTranspose = w.matrix := PauliString.toOp_isHermitian w
    have hc := congrArg star htr
    simpa only [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, herm, star_zero] using hc
  unfold Orthogonal
  rw [XYZZeroField.bondDensity_eq, XYZZeroField.translationSum_exchange]
  simp only [Finset.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, zero, Finset.sum_const_zero, smul_zero]

/-- The nonzero exchange forces the locally determined multipliers at adjacent sites
to agree. Periodicity then gives one multiplier on the entire ring. -/
private theorem common_scalar {N} (size : 6 ≤ N) (p : Parameters) (hne : couplings p ≠ 0)
    (Q : Op (Fin 2) (Fin N)) (prop : ∀ s, ∃ c : ℂ, endpointTable Q s [] = c • couplings p ∧
      endpointTable Q (offset s 1) [] = c • couplings p) :
    ∃ c : ℂ, ∀ s, endpointTable Q s [] = c • couplings p := by
  classical
  have : NeZero N := ⟨by omega⟩
  choose c here next using prop
  have move (s : Fin N) : c (offset s 1) = c s :=
    smul_left_injective ℂ hne ((here _).symm.trans (next s))
  have travel (j : ℕ) : c (offset 0 j) = c 0 := by
    induction j with
    | zero => simp
    | succ j ih => rw [← offset_add, move, ih]
  refine ⟨c 0, fun s => ?_⟩
  rw [here]
  have at_s : offset 0 s.val = s := Fin.ext (by simp [Nat.mod_eq_of_lt s.isLt])
  rw [← at_s, travel]

private theorem residual_range {N} (size : 6 ≤ N) (p : Parameters) (Q : Op (Fin 2) (Fin N))
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N 2) (c : ℂ)
    (tables : ∀ s, endpointTable Q s [] = c • couplings p) :
    Q - c • Chain.translationSum .periodic (by omega : 2 ≤ N) (bondDensity p) ∈
      Chain.rangeLE (Fin 2) .periodic N 1 := by
  apply reduce_of_top_zero (by omega) (Submodule.sub_mem _ hQ
    (Submodule.smul_mem _ _ (Chain.translationSum_mem_rangeLE _ le_rfl _)))
  intro s v left right
  have label {x : Pauli} (h : x ≠ .I) : ∃ a : Fin 3, x = axis a := by
    cases x
    · exact (h rfl).elim
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨2, rfl⟩
  obtain ⟨a, ha⟩ := label left
  obtain ⟨b, hb⟩ := label right
  have vform : v = ![axis a, axis b] := by
    funext i
    fin_cases i
    · exact ha
    · exact hb
  rw [vform, PauliWord.coeff_sub, PauliWord.coeff_smul, ← pair_table, ← pair_table,
    tables, exchange_table p size]
  simp

/-- Adjacent proportional endpoint tables characterize strict two-site solutions
when the exchange is nonzero. The field can point in any direction. -/
theorem twoLocalUnique_of_adjacent_proportional (p : Parameters) (hne : couplings p ≠ 0)
    (adjacent : ∀ {N}, 6 ≤ N → ∀ {Q : Op (Fin 2) (Fin N)},
      Q ∈ Chain.rangeLE (Fin 2) .periodic N 2 →
      ⁅hamiltonian .periodic p N, Q⁆ ∈ Chain.rangeLE (Fin 2) .periodic N 2 →
      ∀ s, ∃ c : ℂ, endpointTable Q s [] = c • couplings p ∧
        endpointTable Q (offset s 1) [] = c • couplings p) :
    TwoLocalUnique (periodic.family p) (bondDensity p) := by
  refine ⟨6, le_rfl, fun N _ size Q => ?_⟩
  change Op (Fin 2) (Fin N) at Q
  let B := Chain.translationSum .periodic (by omega : 2 ≤ N) (bondDensity p)
  change (Q ∈ Chain.rangeLE (Fin 2) .periodic N 2 ∧
      (∀ Y ∈ Chain.rangeLE (Fin 2) .periodic N 1, Orthogonal Y Q) ∧
      ⁅hamiltonian .periodic p N, Q⁆ ∈ Chain.rangeLE (Fin 2) .periodic N 2) ↔
    ∃ c : ℂ, Q = c • B
  constructor
  · rintro ⟨localQ, orth, comm⟩
    obtain ⟨c, tables⟩ := common_scalar size p hne Q (adjacent size localQ comm)
    let R := Q - c • B
    have low : R ∈ Chain.rangeLE (Fin 2) .periodic N 1 :=
      residual_range size p Q localQ c tables
    have hQ : (R.conjTranspose * Q).trace = 0 := orth R low
    have hB : (R.conjTranspose * B).trace = 0 := strict_bond p size low
    have self : (R.conjTranspose * R).trace = 0 := by
      change (R.conjTranspose * (Q - c • B)).trace = 0
      rw [mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, hQ, hB, smul_zero, sub_zero]
    exact ⟨c, sub_eq_zero.mp (Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp self)⟩
  · rintro ⟨c, rfl⟩
    refine ⟨Submodule.smul_mem _ _ (Chain.translationSum_mem_rangeLE _ le_rfl _), ?_, ?_⟩
    · intro Y low
      have z : (Y.conjTranspose * B).trace = 0 := strict_bond p size low
      simp only [Orthogonal, Matrix.mul_smul, Matrix.trace_smul, z, smul_zero]
    · have hH : hamiltonian .periodic p N = B + XXX.field p N := by
        simpa [B, XYZZeroField.bondDensity_eq] using XXX.hamiltonian_eq_exchange_add_field p (by omega : 2 ≤ N)
      have bf : ⁅B, XXX.field p N⁆ ∈ Chain.rangeLE (Fin 2) .periodic N 2 :=
        Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.bond_sum_lie_mem _ _
          (XXX.field_mem_rangeLE_one .periodic p N)
      rw [hH, lie_smul, add_lie, lie_self, zero_add, ← lie_skew (XXX.field p N) B]
      exact Submodule.smul_mem _ _ (Submodule.neg_mem _ bf)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
