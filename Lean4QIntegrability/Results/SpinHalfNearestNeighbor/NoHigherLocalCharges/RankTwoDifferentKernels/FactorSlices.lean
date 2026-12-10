module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TopShape
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Density
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels.UniquePair
import Mathlib.LinearAlgebra.CrossProduct

/-! Factor a compatible pair of families of three-site slices through one matrix.
The nonzero minor of the exchange makes the vertically stacked cross-product maps
injective, and the corresponding horizontal maps surjective. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters rankTwoDifferentKernels rank_le_one_iff_minors)
open PlanarInPlane (crossTable)
open XYZZeroField (couplings)

private abbrev Slice := Matrix (Fin 3) (Fin 3) ℂ
private abbrev BlockIndex := Pauli × Fin 3

private def vertical (F : Pauli → Slice) : Matrix BlockIndex (Fin 3) ℂ :=
  fun i j => F i.1 i.2 j

private def horizontal (F : Pauli → Slice) : Matrix (Fin 3) BlockIndex ℂ :=
  fun i j => F j.1 i j.2

private theorem left_inverse (A : Slice) (minor : ∃ r s k l, A r k * A s l ≠ A r l * A s k) :
    ∃ B : Matrix (Fin 3) BlockIndex ℂ, B * vertical (fun u => A * crossTable u) = 1 := by
  let U := vertical (fun u => A * crossTable u)
  have ker (v : Fin 3 → ℂ) (zero : U.mulVec v = 0) : v = 0 := by
    by_contra vn
    have parallel (i : Fin 3) : ∃ c : ℂ, c • v = A i := by
      have hcross : crossProduct (A i) v = 0 := by
        funext j
        have hx := congrFun zero (.X, i)
        have hy := congrFun zero (.Y, i)
        have hz := congrFun zero (.Z, i)
        simp [U, vertical, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fin.sum_univ_three,
          crossTable] at hx hy hz
        fin_cases j <;> simp [cross_apply]
        · linear_combination hx
        · linear_combination hy
        · linear_combination hz
      have rev : crossProduct v (A i) = 0 := by rw [← cross_anticomm, hcross, neg_zero]
      have dep := mt crossProduct_ne_zero_iff_linearIndependent.mpr (not_ne_iff.mpr rev)
      simpa [LinearIndependent.pair_iff' vn] using dep
    obtain ⟨r, s, k, l, nonzero⟩ := minor
    obtain ⟨a, ha⟩ := parallel r
    obtain ⟨b, hb⟩ := parallel s
    apply nonzero
    rw [← ha, ← hb]
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  have inj : Function.Injective U.mulVec := by
    intro x y he
    exact sub_eq_zero.mp (ker (x-y) (by rw [Matrix.mulVec_sub, he, sub_self]))
  exact Matrix.vecMul_surjective_iff_exists_left_inverse.mp
    (Matrix.mulVec_injective_iff.mp inj).vecMul_surjective

private theorem right_inverse (A : Slice) (minor : ∃ r s k l, A r k * A s l ≠ A r l * A s k) :
    ∃ B : Matrix BlockIndex (Fin 3) ℂ, horizontal (fun v => crossTable v * A) * B = 1 := by
  have minorT : ∃ r s k l, A.transpose r k * A.transpose s l ≠ A.transpose r l * A.transpose s k := by
    obtain ⟨r, s, k, l, h⟩ := minor
    exact ⟨k, l, r, s, by simpa [Matrix.transpose_apply, mul_comm] using h⟩
  obtain ⟨L, hL⟩ := left_inverse A.transpose minorT
  have skew (u : Pauli) : (crossTable u).transpose = -crossTable u := by
    ext i j
    cases u <;> fin_cases i <;> fin_cases j <;> simp [crossTable]
  have tr : (horizontal (fun u => crossTable u * A)).transpose =
      -vertical (fun u => A.transpose * crossTable u) := by
    ext ⟨u,i⟩ j
    change (crossTable u * A).transpose i j = -(A.transpose * crossTable u) i j
    rw [Matrix.transpose_mul, skew, Matrix.mul_neg, Matrix.neg_apply]
  refine ⟨-L.transpose, Matrix.transpose_injective ?_⟩
  rw [Matrix.transpose_mul, Matrix.transpose_neg, Matrix.transpose_transpose, tr,
    Matrix.neg_mul, Matrix.mul_neg, neg_neg, hL, Matrix.transpose_one]

/-- Every solution of the four-site boundary equation factors both adjacent triples
through a common complex matrix. -/
theorem factor_slices_of_rank {p : Parameters} (hr : 2 ≤ p.J.rank)
    (X Y : Pauli → Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ u v, X u * crossTable v * couplings p = couplings p * crossTable u * Y v) :
    ∃ D : Matrix (Fin 3) (Fin 3) ℂ, (∀ u, X u = couplings p * crossTable u * D) ∧
      ∀ v, Y v = D * crossTable v * couplings p := by
  let A := couplings p
  have minor : ∃ r s k l, A r k * A s l ≠ A r l * A s k := by
    have nonzero : ¬ p.J.rank ≤ 1 := by omega
    rw [rank_le_one_iff_minors] at nonzero
    push Not at nonzero
    obtain ⟨r,s,k,l,m⟩ := nonzero
    exact ⟨r,s,k,l,by simpa [A, couplings, ← Complex.ofReal_mul] using m⟩
  let U := vertical (fun u => A * crossTable u)
  let V := horizontal (fun v => crossTable v * A)
  obtain ⟨L, hL⟩ := left_inverse A minor
  obtain ⟨R, hR⟩ := right_inverse A minor
  change L * U = 1 at hL
  change V * R = 1 at hR
  have compatible : vertical X * V = U * horizontal Y := by
    ext ⟨u,i⟩ ⟨v,j⟩
    change (X u * (crossTable v * A)) i j = (A * crossTable u * Y v) i j
    simpa only [← Matrix.mul_assoc] using congrArg (fun M : Slice => M i j) (h u v)
  let D := horizontal Y * R
  have first : vertical X = U * D := by
    rw [show U * D = U * (horizontal Y * R) from rfl, ← Matrix.mul_assoc, ← compatible,
      Matrix.mul_assoc, hR, Matrix.mul_one]
  have second : horizontal Y = D * V := by
    calc
      horizontal Y = L * (U * horizontal Y) := by rw [← Matrix.mul_assoc, hL, Matrix.one_mul]
      _ = L * ((U * D) * V) := by rw [← compatible, ← first]
      _ = D * V := by rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hL, Matrix.one_mul]
  refine ⟨D, fun u => Matrix.ext (fun i j => congrArg (fun M => M (u,i) j) first), ?_⟩
  intro v
  rw [Matrix.mul_assoc]
  exact Matrix.ext fun i j => congrArg (fun M => M i (v,j)) second

/-- Factor the slices on the registered rank-two distinct-kernel subdomain. -/
theorem factor_slices {p : Parameters} (hp : rankTwoDifferentKernels p)
    (X Y : Pauli → Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ u v, X u * crossTable v * couplings p = couplings p * crossTable u * Y v) :
    ∃ D : Matrix (Fin 3) (Fin 3) ℂ, (∀ u, X u = couplings p * crossTable u * D) ∧
      ∀ v, Y v = D * crossTable v * couplings p :=
  factor_slices_of_rank (by rw [hp.1]) X Y h

/-- The same scalar classifies a neighboring pair for an invertible exchange or
a rank-two exchange with different null spaces. -/
theorem eq_smul_pair_of_rankTwo_or_det {p : Parameters}
    (hp : rankTwoDifferentKernels p ∨ p.J.det ≠ 0)
    (X Y : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ i e j, XYZZeroField.triple X (couplings p) i e j = XYZZeroField.triple (couplings p) Y i e j) :
    ∃ c : ℂ, X = c • couplings p ∧ Y = c • couplings p := by
  rcases hp with rankTwo | det
  · exact eq_smul_pair rankTwo X Y h
  · apply eq_smul_pair_of_det _ X Y h
    change (Complex.ofRealHom.mapMatrix p.J).det ≠ 0
    rw [← RingHom.map_det]
    exact Complex.ofReal_ne_zero.mpr det

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
