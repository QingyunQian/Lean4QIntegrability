module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XYZZeroField.Density
import Mathlib.LinearAlgebra.CrossProduct
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! Uniqueness of neighboring bond coefficients for distinct exchange null lines. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels

open Lean4QIntegrability.SpinHalfNearestNeighbor XYZZeroField

private abbrev V := Fin 3 → ℂ
private abbrev M := Matrix (Fin 3) (Fin 3) ℂ

private theorem multiple {a x : V} (ha : a ≠ 0) (h : crossProduct a x = 0) :
    ∃ c : ℂ, c • a = x := by
  have dep := mt crossProduct_ne_zero_iff_linearIndependent.mpr (not_ne_iff.mpr h)
  simpa [LinearIndependent.pair_iff' ha] using dep

private theorem cross_separates {a b x : V} (pair : crossProduct a b ≠ 0)
    (ax : crossProduct a x = 0) (bx : crossProduct b x = 0) : x = 0 := by
  by_contra h
  obtain ⟨s, rfl⟩ := multiple h (by rw [← cross_anticomm, ax, neg_zero])
  obtain ⟨t, rfl⟩ := multiple h (by rw [← cross_anticomm, bx, neg_zero])
  simp [cross_self] at pair

private theorem coupling_geometry {p : Parameters} (hp : rankTwoDifferentKernels p) :
    ∃ (n : V) (i : Fin 3), dotProduct ((couplings p) i) n ≠ 0 ∧
      (∀ z : V, (couplings p).transpose.mulVec z = 0 → ∃ t : ℂ, t • n = z) ∧
      ∃ r s, crossProduct ((couplings p) r) ((couplings p) s) ≠ 0 := by
  let A := couplings p
  let K := LinearMap.ker p.J.transpose.mulVecLin
  let L := LinearMap.ker p.J.mulVecLin
  have nr : p.J.rank + Module.finrank ℝ L = 3 := by
    simpa [L, Matrix.rank] using p.J.mulVecLin.finrank_range_add_finrank_ker
  have nl : p.J.transpose.rank + Module.finrank ℝ K = 3 := by
    simpa [K, Matrix.rank] using p.J.transpose.mulVecLin.finrank_range_add_finrank_ker
  rw [Matrix.rank_transpose] at nl
  have rankJ := hp.1
  have different : ¬ K ≤ L := by
    intro inc
    have same := Submodule.eq_of_le_of_finrank_eq inc (by omega)
    apply hp.2
    intro v
    change v ∈ L ↔ v ∈ K
    rw [same]
  obtain ⟨v, hv, hn⟩ := Set.not_subset.mp different
  obtain ⟨i, hi⟩ : ∃ i, (p.J.mulVec v) i ≠ 0 := by
    by_contra! h
    exact hn (funext h)
  have vn : v ≠ 0 := by
    intro h
    simp [h] at hi
  have kerLine (w : Fin 3 → ℝ) (hw : p.J.transpose.mulVec w = 0) : ∃ t : ℝ, t • v = w := by
    obtain ⟨t, ht⟩ := exists_smul_eq_of_finrank_eq_one (by omega : Module.finrank ℝ K = 1)
      (x := (⟨v, hv⟩ : K)) (fun hz => vn (congrArg Subtype.val hz)) (⟨w, hw⟩ : K)
    exact ⟨t, congrArg Subtype.val ht⟩
  let n : V := fun j => v j
  refine ⟨n, i, ?_, ?_, ?_⟩
  · simpa [n, couplings, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using Complex.ofReal_ne_zero.mpr hi
  · intro z zero
    have re : p.J.transpose.mulVec (fun j => (z j).re) = 0 := by
      funext j
      simpa [couplings, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrArg Complex.re (congrFun zero j)
    have im : p.J.transpose.mulVec (fun j => (z j).im) = 0 := by
      funext j
      simpa [couplings, Matrix.mulVec, dotProduct, Fin.sum_univ_three] using
        congrArg Complex.im (congrFun zero j)
    obtain ⟨r, hr⟩ := kerLine _ re
    obtain ⟨s, hs⟩ := kerLine _ im
    exact ⟨⟨r,s⟩, funext fun j => Complex.ext (by simpa [n] using congrFun hr j)
      (by simpa [n] using congrFun hs j)⟩
  · obtain ⟨⟨r,s,k,l,minor⟩, _⟩ := rank_two_iff_minor_and_det.mp rankJ
    have ne : A r k * A s l ≠ A r l * A s k := by
      simpa [A, couplings, ← Complex.ofReal_mul] using minor
    refine ⟨r, s, fun h => ?_⟩
    have row : A r ≠ 0 := by
      intro zero
      simp [zero] at ne
    obtain ⟨t, ht⟩ := multiple row h
    apply ne
    change t • A r = A s at ht
    rw [← ht]
    simp [mul_comm, mul_left_comm, mul_assoc]

private def Compatible (A Y : M) (a x : V) : Prop :=
  ∀ j, crossProduct x (A.col j) = crossProduct a (Y.col j)

private theorem compatible_add {A Y : M} {a x b y : V}
    (h : Compatible A Y a x) (g : Compatible A Y b y) : Compatible A Y (a+b) (x+y) := by
  intro j
  simp [h j, g j]

private theorem compatible_sub {A Y : M} {a x b y : V}
    (h : Compatible A Y a x) (g : Compatible A Y b y) : Compatible A Y (a-b) (x-y) := by
  intro j
  simp [h j, g j]

private theorem orthogonal {A Y : M} {a x : V} (h : Compatible A Y a x) :
    A.transpose.mulVec (crossProduct a x) = 0 := by
  funext j
  change dotProduct (A.col j) (crossProduct a x) = 0
  rw [triple_product_permutation, h j, dot_self_cross]

/-- Compatibility forces each row to be parallel to its partner. First use the
left null line on rows transverse to the column plane. Adding and subtracting one
transverse row gives the assertion on the plane as well. -/
private theorem parallel {A Y : M} {n a₀ x₀ : V} (outside : dotProduct a₀ n ≠ 0)
    (line : ∀ z : V, A.transpose.mulVec z = 0 → ∃ t : ℂ, t • n = z)
    (anchor : Compatible A Y a₀ x₀) {a x : V} (h : Compatible A Y a x) :
    crossProduct a x = 0 := by
  have transverse {b y : V} (g : Compatible A Y b y) (out : dotProduct b n ≠ 0) :
      crossProduct b y = 0 := by
    obtain ⟨t, ht⟩ := line _ (orthogonal g)
    have perp := dot_self_cross b y
    rw [← ht, dotProduct_smul, smul_eq_mul] at perp
    have tz := (mul_eq_zero.mp perp).resolve_right out
    simpa [tz] using ht.symm
  by_cases out : dotProduct a n = 0
  · have plus := transverse (compatible_add h anchor) (by simpa [add_dotProduct, out] using outside)
    have minus := transverse (compatible_sub h anchor) (by simpa [sub_dotProduct, out] using outside)
    have zero := transverse anchor outside
    simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply, zero] at plus minus
    funext j
    have p := congrFun plus j
    have m := congrFun minus j
    simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] at p m ⊢
    linear_combination (p + m) / 2
  · exact transverse h out

private theorem scaled_annihilate {a x b y : V} {c : ℂ}
    (mix : crossProduct a y + crossProduct b x = 0) (scale : x = c • a) :
    crossProduct a (y - c • b) = 0 := by
  rw [scale, map_smul, ← cross_anticomm a b, smul_neg, ← sub_eq_add_neg] at mix
  simpa using mix

private theorem scalar_pair (A X Y : M)
    (h : ∀ i e j, triple X A i e j = triple A Y i e j)
    (par : ∀ {a x : V}, Compatible A Y a x → crossProduct a x = 0)
    {r s : Fin 3} (independent : crossProduct (A r) (A s) ≠ 0) :
    ∃ c : ℂ, X = c • A ∧ Y = c • A := by
  have rows (i : Fin 3) : Compatible A Y (A i) (X i) := by
    intro j
    funext e
    exact h i e j
  have mixed (i j : Fin 3) : crossProduct (A i) (X j) + crossProduct (A j) (X i) = 0 := by
    simpa [par (rows i), par (rows j)] using par (compatible_add (rows i) (rows j))
  have rn : A r ≠ 0 := by
    intro zero
    simp [zero] at independent
  have sn : A s ≠ 0 := by
    intro zero
    simp [zero] at independent
  obtain ⟨c, hc⟩ := multiple rn (par (rows r))
  obtain ⟨d, hd⟩ := multiple sn (par (rows s))
  have cs := scaled_annihilate (mixed r s) hc.symm
  rw [← hd, ← sub_smul, map_smul] at cs
  have same := sub_eq_zero.mp ((smul_eq_zero.mp cs).resolve_right independent)
  subst d
  have xrow (i : Fin 3) : X i = c • A i := sub_eq_zero.mp <|
    cross_separates independent (scaled_annihilate (mixed r i) hc.symm)
      (scaled_annihilate (mixed s i) hd.symm)
  refine ⟨c, Matrix.ext fun i j => congrFun (xrow i) j, ?_⟩
  have ycol (j : Fin 3) : Y.col j = c • A.col j := by
    have kill (i : Fin 3) : crossProduct (A i) (Y.col j - c • A.col j) = 0 := by
      have g := rows i j
      rw [xrow i] at g
      simpa [sub_eq_zero] using g.symm
    exact sub_eq_zero.mp (cross_separates independent (kill r) (kill s))
  exact Matrix.ext fun i j => congrFun (ycol j) i

/-- Equality of the three-Pauli coefficients forces both neighboring complex
couplings to be the same scalar multiple of the physical exchange. -/
public theorem eq_smul_pair {p : Parameters} (hp : rankTwoDifferentKernels p)
    (X Y : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ i e j, triple X (couplings p) i e j = triple (couplings p) Y i e j) :
    ∃ c : ℂ, X = c • couplings p ∧ Y = c • couplings p := by
  obtain ⟨n, i, outside, line, r, s, independent⟩ := coupling_geometry hp
  have anchor : Compatible (couplings p) Y ((couplings p) i) (X i) :=
    fun j => funext fun e => h i e j
  exact scalar_pair _ X Y h (fun g => parallel outside line anchor g) independent

/-- For an invertible exchange the column space already fills the ambient
space, so the kernel equation forces each compatible pair to be parallel. -/
public theorem eq_smul_pair_of_det {A : Matrix (Fin 3) (Fin 3) ℂ} (invertible : A.det ≠ 0)
    (X Y : Matrix (Fin 3) (Fin 3) ℂ) (h : ∀ i e j, triple X A i e j = triple A Y i e j) :
    ∃ c : ℂ, X = c • A ∧ Y = c • A := by
  apply scalar_pair A X Y h (r := 0) (s := 1)
  · intro a x eq
    exact A.transpose.eq_zero_of_mulVec_eq_zero (by simpa using invertible) (orthogonal eq)
  · apply crossProduct_ne_zero_iff_linearIndependent.mpr
    let pick : Fin 2 → Fin 3 := ![0, 1]
    have inj : Function.Injective pick := by decide
    have pair := (A.linearIndependent_rows_of_det_ne_zero invertible).comp pick inj
    have rows : A.row ∘ pick = ![A 0, A 1] := by
      funext i
      fin_cases i <;> rfl
    rwa [rows] at pair

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.RankTwoDifferentKernels
