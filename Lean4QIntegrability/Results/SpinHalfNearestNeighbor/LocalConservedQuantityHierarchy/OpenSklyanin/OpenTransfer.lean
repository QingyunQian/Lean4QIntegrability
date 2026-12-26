module

public import Lean4QIntegrability.Core.Spin.Pauli
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.CommutingCoefficients
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.MatrixSeries
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.SpectralCurve
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.Transfer
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-! Open double-row eight-vertex transfer matrix over an arbitrary commutative ring.
Provides symmetry, regular-point normalization `T(1, 0) = 2 • 1`, exact six-vertex
total-spin conservation at `g = 0`, and real coefficients (hence Hermitian Taylor
coefficients) for real couplings `(g, z)`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin

open scoped Kronecker
open Matrix PowerSeries
open XYZZeroField (Spin Pair Weights weights vertex Series TwoSeries
  squareRoot radicandTail denominator parallelSeries parallelSeries_zero matrixSeries
  coeff_matrixSeries)
abbrev zrow {K : Type*} [CommRing K] := @XYZZeroField.row K _

noncomputable section

section CommRing

variable {K L : Type*} [CommRing K] [CommRing L]

/-- Symmetry of each eight-vertex auxiliary matrix under swapping physical indices
and transposing auxiliary indices. -/
theorem vertex_transpose (g A B : K) (s t : Spin) :
    (vertex g A B t s).transpose = vertex g A B s t := by
  ext i j
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [vertex, weights, Weights.matrix]

/-- Reversed auxiliary row, defined as the transpose of the forward row with swapped
physical indices. -/
def rowRev (g A B : K) (N : ℕ) (s t : Fin N → Spin) : Matrix Spin Spin K :=
  (zrow g A B N t s).transpose

@[simp] theorem rowRev_zero (g A B : K) (s t : Fin 0 → Spin) :
    rowRev g A B 0 s t = 1 := by
  simp [rowRev, zrow, XYZZeroField.row]

theorem rowRev_succ (g A B : K) (N : ℕ) (s t : Fin (N + 1) → Spin) :
    rowRev g A B (N + 1) s t =
      rowRev g A B N (Fin.tail s) (Fin.tail t) * vertex g A B (s 0) (t 0) := by
  rw [rowRev, zrow, XYZZeroField.row, Matrix.transpose_mul, vertex_transpose]
  rfl

/-- Double-row monodromy matrix on the auxiliary spin space before taking the trace. -/
def doubleAux (g A B : K) (N : ℕ) (s t : Fin N → Spin) : Matrix Spin Spin K :=
  ∑ m : Fin N → Spin, zrow g A B N s m * rowRev g A B N m t

theorem doubleAux_transpose (g A B : K) (N : ℕ) (s t : Fin N → Spin) :
    (doubleAux g A B N t s).transpose = doubleAux g A B N s t := by
  simp only [doubleAux, Matrix.transpose_sum, Matrix.transpose_mul, rowRev,
    Matrix.transpose_transpose]

/-- Open double-row eight-vertex transfer matrix with trivial (identity) K-matrices. -/
def openTransfer (g A B : K) (N : ℕ) : Matrix (Fin N → Spin) (Fin N → Spin) K :=
  fun s t => (doubleAux g A B N s t).trace

theorem openTransfer_transpose (g A B : K) (N : ℕ) :
    (openTransfer g A B N).transpose = openTransfer g A B N := by
  ext s t
  change (doubleAux g A B N t s).trace = (doubleAux g A B N s t).trace
  rw [← Matrix.trace_transpose, doubleAux_transpose]

private theorem vertex_regular_unit (g : K) (s t : Spin) :
    ∑ m : Spin, vertex g 1 0 s m * vertex g 1 0 m t =
      if s = t then (1 : Matrix Spin Spin K) else 0 := by
  ext i j
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [vertex, weights, Weights.matrix, Matrix.mul_apply, Fin.sum_univ_two]

private theorem doubleAux_regular (g : K) (N : ℕ) (s t : Fin N → Spin) :
    doubleAux g 1 0 N s t = if s = t then (1 : Matrix Spin Spin K) else 0 := by
  induction N with
  | zero =>
    have hst : s = t := funext fun i => i.elim0
    simp [doubleAux, zrow, XYZZeroField.row, hst]
  | succ N ih =>
    unfold doubleAux
    rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Spin)).sum_comp]
    simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, zrow, XYZZeroField.row, rowRev_succ,
      Fin.cons_zero, Fin.tail_cons]
    have hmid (m0 : Spin) :
        ∑ m' : Fin N → Spin,
          (vertex g 1 0 (s 0) m0 * XYZZeroField.row g 1 0 N (Fin.tail s) m') *
            (rowRev g 1 0 N m' (Fin.tail t) * vertex g 1 0 m0 (t 0)) =
          vertex g 1 0 (s 0) m0 * doubleAux g 1 0 N (Fin.tail s) (Fin.tail t) *
            vertex g 1 0 m0 (t 0) := by
      simp only [doubleAux, zrow, Finset.mul_sum, Finset.sum_mul, Matrix.mul_assoc]
    simp_rw [hmid, ih]
    by_cases htail : Fin.tail s = Fin.tail t
    · simp only [htail, ↓reduceIte, mul_one, vertex_regular_unit]
      have hiff : s = t ↔ s 0 = t 0 := by
        constructor
        · intro h; exact congrFun h 0
        · intro h0
          rw [← Fin.cons_self_tail s, ← Fin.cons_self_tail t, h0, htail]
      by_cases h0 : s 0 = t 0
      · simp [hiff.mpr h0]
      · simp [h0, mt hiff.mp h0]
    · have hne : s ≠ t := fun h => htail (congrArg Fin.tail h)
      simp [htail, hne]

/-- At the regular point `(A, B) = (1, 0)`, the open double-row transfer matrix
is `2 • 1` at every chain length. -/
theorem openTransfer_regular (g : K) (N : ℕ) :
    openTransfer g 1 0 N = (2 : K) • (1 : Matrix (Fin N → Spin) (Fin N → Spin) K) := by
  ext s t
  simp only [openTransfer, doubleAux_regular, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs with h
  · simp [Matrix.trace, Matrix.diag]
  · simp

private theorem mapVertex (f : K →+* L) (g A B : K) (s t : Spin) :
    f.mapMatrix (vertex g A B s t) = vertex (f g) (f A) (f B) s t := by
  ext i j
  change f ((weights g A B).matrix (i, s) (j, t)) = _
  simp [vertex, weights, Weights.matrix, apply_ite f]

private theorem mapRow (f : K →+* L) (g A B : K) (N : ℕ) (s t : Fin N → Spin) :
    f.mapMatrix (zrow g A B N s t) = zrow (f g) (f A) (f B) N s t := by
  induction N with
  | zero => simp [zrow, XYZZeroField.row]
  | succ N ih => simp only [zrow, XYZZeroField.row, map_mul, mapVertex, ih]

private theorem mapRowRev (f : K →+* L) (g A B : K) (N : ℕ) (s t : Fin N → Spin) :
    f.mapMatrix (rowRev g A B N s t) = rowRev (f g) (f A) (f B) N s t := by
  ext i j
  exact congrFun (congrFun (mapRow f g A B N t s) j) i

private theorem mapDoubleAux (f : K →+* L) (g A B : K) (N : ℕ) (s t : Fin N → Spin) :
    f.mapMatrix (doubleAux g A B N s t) = doubleAux (f g) (f A) (f B) N s t := by
  simp only [doubleAux, map_sum, map_mul, mapRow, mapRowRev]

theorem mapOpenTransfer (f : K →+* L) (g A B : K) (N : ℕ) :
    f.mapMatrix (openTransfer g A B N) = openTransfer (f g) (f A) (f B) N := by
  ext s t
  change f (doubleAux g A B N s t).trace = _
  rw [AddMonoidHom.map_trace]
  exact congrArg Matrix.trace (mapDoubleAux f g A B N s t)

/-- Number of down spins in a basis configuration. -/
def spinSum {N : ℕ} (s : Fin N → Spin) : ℕ :=
  ∑ i : Fin N, (s i).val

private theorem vertex_zero_neutral (A B : K) (s t i j : Spin)
    (hne : vertex 0 A B s t i j ≠ 0) :
    i.val + s.val = j.val + t.val := by
  fin_cases s <;> fin_cases t <;> fin_cases i <;> fin_cases j <;>
    simp [vertex, weights, Weights.matrix] at hne ⊢

private theorem row_zero_neutral (A B : K) (N : ℕ) (s t : Fin N → Spin) (i j : Spin)
    (hne : zrow 0 A B N s t i j ≠ 0) :
    i.val + spinSum s = j.val + spinSum t := by
  induction N generalizing i with
  | zero =>
    have hij : i = j := by
      by_contra h
      simp [zrow, XYZZeroField.row, h] at hne
    simp [hij, spinSum]
  | succ N ih =>
    rw [zrow, XYZZeroField.row, Matrix.mul_apply] at hne
    obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have h1 := vertex_zero_neutral A B (s 0) (t 0) i m (left_ne_zero_of_mul hm)
    have h2 := ih (Fin.tail s) (Fin.tail t) m (right_ne_zero_of_mul hm)
    simp only [spinSum, Fin.sum_univ_succ]
    change i.val + ((s 0).val + spinSum (Fin.tail s)) =
      j.val + ((t 0).val + spinSum (Fin.tail t))
    omega

private theorem rowRev_zero_neutral (A B : K) (N : ℕ) (s t : Fin N → Spin) (i j : Spin)
    (hne : rowRev 0 A B N s t i j ≠ 0) :
    i.val + spinSum s = j.val + spinSum t := by
  have h := row_zero_neutral A B N t s j i hne
  omega

private theorem doubleAux_zero_neutral (A B : K) (N : ℕ) (s t : Fin N → Spin) (i k : Spin)
    (hne : doubleAux 0 A B N s t i k ≠ 0) :
    i.val + spinSum s = k.val + spinSum t := by
  rw [doubleAux, Matrix.sum_apply] at hne
  obtain ⟨m, _, hm⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
  rw [Matrix.mul_apply] at hm
  obtain ⟨j, _, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hm
  have h1 := row_zero_neutral A B N s m i j (left_ne_zero_of_mul hj)
  have h2 := rowRev_zero_neutral A B N m t j k (right_ne_zero_of_mul hj)
  omega

/-- At `g = 0` (the six-vertex case), the open double-row transfer matrix preserves
total spin. -/
theorem openTransfer_zero_neutral (A B : K) (N : ℕ) (s t : Fin N → Spin)
    (hne : spinSum s ≠ spinSum t) :
    openTransfer 0 A B N s t = 0 := by
  change (∑ i : Spin, doubleAux 0 A B N s t i i) = 0
  refine Finset.sum_eq_zero fun i _ => ?_
  by_contra h
  have eq := doubleAux_zero_neutral A B N s t i i h
  omega

end CommRing

/-! ### Complex formal series, six-vertex neutrality, and Hermiticity -/

/-- Operators preserving total `S^z` eigenvalue. -/
def Neutral {N : ℕ} (M : Op Spin (Fin N)) : Prop :=
  ∀ s t, spinSum s ≠ spinSum t → M s t = 0

/-- Subalgebra of total-spin-preserving operators on `N` qubits. -/
def neutralSubalgebra (N : ℕ) : Subalgebra ℂ (Op Spin (Fin N)) where
  carrier := {M | Neutral M}
  mul_mem' {A B} hA hB s t hst := by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun m _ => ?_
    by_cases hsm : spinSum s = spinSum m
    · rw [hB m t (by omega), mul_zero]
    · rw [hA s m hsm, zero_mul]
  one_mem' s t hst := by
    have : s ≠ t := fun h => hst (congrArg spinSum h)
    simp [this]
  add_mem' {A B} hA hB s t hst := by
    simp [hA s t hst, hB s t hst]
  zero_mem' _ _ _ := rfl
  algebraMap_mem' c s t hst := by
    have : s ≠ t := fun h => hst (congrArg spinSum h)
    simp [Algebra.algebraMap_eq_smul_one, this]

private theorem siteZ_apply {N : ℕ} (j : Fin N) (s t : Fin N → Spin) :
    Op.site (Pauli.matrix .Z) j s t =
      if s = t then (1 - 2 * ((s j).val : ℂ)) else 0 := by
  simp only [Op.site, Op.tensor_apply]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte]
    rw [Fintype.prod_eq_single j]
    · rw [Function.update_self]
      rcases s j with ⟨v, hv⟩
      have : v = 0 ∨ v = 1 := by omega
      rcases this with rfl | rfl <;> norm_num [Pauli.matrix]
    · intro i hi
      simp [Function.update_of_ne hi]
  · simp only [hst, ↓reduceIte]
    have ⟨i, hi⟩ : ∃ i : Fin N, s i ≠ t i := by
      by_contra h
      push Not at h
      exact hst (funext h)
    refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
    by_cases hij : i = j
    · subst hij
      rw [Function.update_self]
      rcases hs : s i with ⟨a, ha⟩
      rcases ht : t i with ⟨b, hb⟩
      have hab : a ≠ b := fun h => hi (by rw [hs, ht]; exact Fin.ext h)
      have : (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) := by omega
      rcases this with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [Pauli.matrix]
    · simp [Function.update_of_ne hij, hi]

private theorem totalZ_apply {N : ℕ} (s t : Fin N → Spin) :
    (∑ j : Fin N, Op.site (Pauli.matrix .Z) j) s t =
      if s = t then ((N : ℂ) - 2 * (spinSum s : ℂ)) else 0 := by
  rw [Matrix.sum_apply]
  simp_rw [siteZ_apply]
  by_cases hst : s = t
  · subst hst
    simp only [↓reduceIte, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.mul_sum, spinSum, Nat.cast_sum]
  · simp [hst]

/-- Every total-spin-preserving operator commutes with the total longitudinal field `∑ Z_j`. -/
theorem neutral_commute_totalZ {N : ℕ} {M : Op Spin (Fin N)} (hM : M ∈ neutralSubalgebra N) :
    Commute (∑ j : Fin N, Op.site (Pauli.matrix .Z) j) M := by
  change Neutral M at hM
  ext s t
  simp only [Matrix.mul_apply, totalZ_apply, ite_mul, zero_mul, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  by_cases hst : spinSum s = spinSum t
  · rw [hst, mul_comm]
  · simp [hM s t hst]

/-- Complex conjugation lifted coefficientwise to formal power series. -/
def starSeries : Series →+* Series :=
  PowerSeries.map (starRingEnd ℂ)

private theorem starSeries_radicand (g z : ℝ) :
    starSeries (radicandTail (g : ℂ) (z : ℂ)) = radicandTail (g : ℂ) (z : ℂ) := by
  simp [starSeries, radicandTail, map_C]

private theorem starSeries_squareRoot (g z : ℝ) :
    starSeries (squareRoot (g : ℂ) (z : ℂ)) = squareRoot (g : ℂ) (z : ℂ) := by
  let r := squareRoot (g : ℂ) (z : ℂ)
  let s := starSeries r
  have hr : r ^ 2 = 1 + radicandTail (g : ℂ) (z : ℂ) := by
    let v := radicandTail (g : ℂ) (z : ℂ)
    have hv0 : constantCoeff v = 0 := by
      simp [v, radicandTail, constantCoeff_X]
    have sub : HasSubst v := HasSubst.of_constantCoeff_zero' hv0
    have bin : (binomialSeries ℂ (1 / 2 : ℚ)) ^ 2 = 1 + (X : PowerSeries ℂ) := by
      rw [sq, ← binomialSeries_add, show (1 / 2 : ℚ) + 1 / 2 = 1 by norm_num,
        show (1 : ℚ) = (1 : ℕ) by norm_num, binomialSeries_nat, pow_one]
    change ((binomialSeries ℂ (1 / 2 : ℚ)).subst v) ^ 2 = 1 + v
    rw [← subst_pow sub, bin, subst_add sub, ← coe_substAlgHom sub, map_one, substAlgHom_X sub]
  have hs : s ^ 2 = 1 + radicandTail (g : ℂ) (z : ℂ) := by
    have h := congrArg starSeries hr
    simpa [s, r, starSeries_radicand] using h
  have hfac : (s - r) * (s + r) = 0 := by
    linear_combination hs - hr
  have hr0 : constantCoeff r = 1 := by
    have hv0 : constantCoeff (radicandTail (g : ℂ) (z : ℂ)) = 0 := by
      simp [radicandTail, constantCoeff_X]
    rw [show r = squareRoot (g : ℂ) (z : ℂ) from rfl, squareRoot, constantCoeff_eq,
      constantCoeff_subst_of_constantCoeff_zero hv0]
    simp
  have hs0 : constantCoeff s = 1 := by
    change constantCoeff (PowerSeries.map (starRingEnd ℂ) r) = 1
    rw [← coeff_zero_eq_constantCoeff_apply, coeff_map, coeff_zero_eq_constantCoeff_apply, hr0,
      map_one]
  have hne : s + r ≠ 0 := by
    intro h0
    have hc := congrArg constantCoeff h0
    rw [map_add, hs0, hr0, map_zero] at hc
    norm_num at hc
  exact sub_eq_zero.mp ((mul_eq_zero.mp hfac).resolve_right hne)

theorem starSeries_parallelSeries (g z : ℝ) :
    starSeries (parallelSeries (g : ℂ) (z : ℂ)) = parallelSeries (g : ℂ) (z : ℂ) := by
  have hden : starSeries (denominator (g : ℂ)) = denominator (g : ℂ) := by
    simp [starSeries, denominator, map_C]
  have hinv_eq : denominator (g : ℂ) * (denominator (g : ℂ))⁻¹ = 1 :=
    PowerSeries.mul_inv_cancel _ (by simp [denominator])
  have hstar_inv : starSeries ((denominator (g : ℂ))⁻¹) = (denominator (g : ℂ))⁻¹ := by
    have h := congrArg starSeries hinv_eq
    rw [map_mul, hden, map_one] at h
    calc starSeries ((denominator (g : ℂ))⁻¹)
        = (denominator (g : ℂ))⁻¹ * (denominator (g : ℂ) * starSeries ((denominator (g : ℂ))⁻¹)) := by
            rw [← mul_assoc, PowerSeries.inv_mul_cancel _ (by simp [denominator]), one_mul]
      _ = (denominator (g : ℂ))⁻¹ := by rw [h, mul_one]
  simp only [parallelSeries, map_mul, map_add, starSeries_squareRoot, hstar_inv]
  simp [starSeries, map_C]

/-- Open double-row transfer matrix viewed as a formal power series of physical operators. -/
def openTransferSeries (g z : ℂ) (N : ℕ) : PowerSeries (Op Spin (Fin N)) :=
  matrixSeries (openTransfer (C g) (parallelSeries g z) X N)

/-- The `k`-th Taylor coefficient of the open double-row transfer matrix. -/
def openTransferCoeff (g z : ℂ) (N k : ℕ) : Op Spin (Fin N) :=
  coeff k (openTransferSeries g z N)

theorem openTransferSeries_zero (g z : ℂ) (N : ℕ) :
    constantCoeff (openTransferSeries g z N) = (2 : ℂ) • (1 : Op Spin (Fin N)) := by
  rw [← coeff_zero_eq_constantCoeff_apply, openTransferSeries, coeff_matrixSeries,
    coeff_zero_eq_constantCoeff]
  change constantCoeff.mapMatrix (openTransfer (C g) (parallelSeries g z) X N) = _
  rw [mapOpenTransfer, constantCoeff_C, parallelSeries_zero, constantCoeff_X, openTransfer_regular]

theorem openTransferCoeff_neutral (z : ℂ) (N k : ℕ) :
    openTransferCoeff 0 z N k ∈ neutralSubalgebra N := by
  change Neutral (openTransferCoeff 0 z N k)
  intro s t hst
  simp only [openTransferCoeff, openTransferSeries, coeff_matrixSeries, Matrix.map_apply]
  rw [map_zero, openTransfer_zero_neutral _ _ N s t hst, map_zero]

/-- For real couplings `(g, z)`, every Taylor coefficient of the open double-row
transfer matrix is real symmetric and therefore Hermitian. -/
theorem openTransferCoeff_isHermitian (g z : ℝ) (N k : ℕ) :
    (openTransferCoeff (g : ℂ) (z : ℂ) N k).IsHermitian := by
  have hreal : starSeries.mapMatrix (openTransfer (C (g : ℂ)) (parallelSeries (g : ℂ) (z : ℂ)) X N) =
      openTransfer (C (g : ℂ)) (parallelSeries (g : ℂ) (z : ℂ)) X N := by
    rw [mapOpenTransfer, starSeries_parallelSeries]
    simp [starSeries, map_C]
  ext s t
  simp only [Matrix.conjTranspose_apply, openTransferCoeff, openTransferSeries,
    coeff_matrixSeries, Matrix.map_apply]
  have htr := congrFun (congrFun (openTransfer_transpose (C (g : ℂ))
    (parallelSeries (g : ℂ) (z : ℂ)) X N) s) t
  change openTransfer (C (g : ℂ)) (parallelSeries (g : ℂ) (z : ℂ)) X N t s =
    openTransfer (C (g : ℂ)) (parallelSeries (g : ℂ) (z : ℂ)) X N s t at htr
  rw [htr]
  have hfix := congrFun (congrFun hreal s) t
  change starSeries (openTransfer (C (g : ℂ)) (parallelSeries (g : ℂ) (z : ℂ)) X N s t) =
    openTransfer (C (g : ℂ)) (parallelSeries (g : ℂ) (z : ℂ)) X N s t at hfix
  have hc := congrArg (coeff k) hfix
  simpa [starSeries, coeff_map] using hc

end

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin
