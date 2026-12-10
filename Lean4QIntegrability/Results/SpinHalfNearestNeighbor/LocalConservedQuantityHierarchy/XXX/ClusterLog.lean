module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.FormalLog
import Mathlib.RingTheory.Polynomial.Pochhammer
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Algebra.Polynomial.Roots

/-! The finite logarithm turns a product of commuting normalized series into a sum.
The coefficient ring itself can be noncommutative. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open Polynomial PowerSeries

/-- The order-n coefficient of the logarithm about the unit. -/
noncomputable def finiteLogCoeff {A : Type*} [Ring A] [Algebra ℂ A]
    (F : PowerSeries A) (n : ℕ) : A :=
  ∑ r ∈ Finset.range n, ((-1 : ℂ) ^ r / (r + 1)) • PowerSeries.coeff n ((F - 1) ^ (r + 1))

theorem finiteLogCoeff_transfer (N n : ℕ) : finiteLogCoeff (transferSeries N) n = logCoeff N n := rfl

private noncomputable def binomPoly (r : ℕ) : Polynomial ℂ :=
  descPochhammer ℂ r * Polynomial.C (r.factorial : ℂ)⁻¹

private theorem binom_eval (m r : ℕ) : (binomPoly r).eval (m : ℂ) = (m.choose r : ℂ) := by
  rw [Nat.cast_choose_eq_descPochhammer_div]
  simp [binomPoly, div_eq_mul_inv]

private theorem binom_const (r : ℕ) : (binomPoly r).coeff 0 = if r = 0 then 1 else 0 := by
  rw [Polynomial.coeff_zero_eq_eval_zero, ← Nat.cast_zero (R := ℂ), binom_eval]
  cases r <;> simp

private theorem poch_linear (r : ℕ) : (descPochhammer ℂ (r + 1)).coeff 1 = (-1 : ℂ) ^ r * r.factorial := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [descPochhammer_succ_right, Polynomial.mul_coeff_one, ih]
    have z : (descPochhammer ℂ (r + 1)).coeff 0 = 0 := by
      rw [Polynomial.coeff_zero_eq_eval_zero]
      simp
    simp [z, Nat.factorial_succ, pow_succ]
    ring

private theorem binom_linear (r : ℕ) : (binomPoly (r + 1)).coeff 1 = (-1 : ℂ) ^ r / (r + 1) := by
  rw [binomPoly, Polynomial.coeff_mul_C, poch_linear, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
  field_simp [Nat.factorial_ne_zero]

private theorem tail_vanish {A : Type*} [Ring A] (F : PowerSeries A)
    (norm : PowerSeries.coeff 0 F = 1) (r n : ℕ) (less : n < r) :
    PowerSeries.coeff n ((F - 1) ^ r) = 0 := by
  induction r generalizing n with
  | zero => omega
  | succ r ih =>
    rw [pow_succ', PowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    rintro ⟨i,j⟩ hij
    have ij : i + j = n := Finset.mem_antidiagonal.mp hij
    by_cases z : i = 0
    · subst i
      rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at norm
      simp [norm]
    · rw [ih j (by omega), mul_zero]

private theorem cut_binom {A : Type*} [AddCommMonoid A] [Module ℂ A] (m n : ℕ) (f : ℕ → A)
    (zero : ∀ i, n < i → f i = 0) :
    ∑ i ∈ Finset.range (n + 1), (m.choose i : ℂ) • f i =
    ∑ i ∈ Finset.range (m + 1), (m.choose i : ℂ) • f i := by
  rcases le_total n m with small | large
  · apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ ne
    rw [zero i (by simp at ne; omega), smul_zero]
  · symm
    apply Finset.sum_subset (Finset.range_mono (by omega))
    intro i _ ne
    rw [Nat.choose_eq_zero_of_lt (by simp at ne; omega), Nat.cast_zero, zero_smul]

private theorem binom_power {A : Type*} [Ring A] [Algebra ℂ A] (F : PowerSeries A) (m : ℕ) :
    F ^ m = ∑ r ∈ Finset.range (m + 1), (m.choose r : ℂ) • (F - 1) ^ r := by
  calc
    F ^ m = ((F - 1)+1) ^ m := by rw [sub_add_cancel]
    _ = _ := by
      rw [(Commute.one_right _).add_pow]
      apply Finset.sum_congr rfl
      intro r _
      simp [Algebra.smul_def, Nat.cast_comm]

private theorem tail_mul_vanish {A : Type*} [Ring A] (F G : PowerSeries A)
    (norm : PowerSeries.coeff 0 F = 1) (r n : ℕ) (less : n < r) :
    PowerSeries.coeff n ((F - 1) ^ r * G) = 0 ∧ PowerSeries.coeff n (G * (F - 1) ^ r) = 0 := by
  constructor <;> rw [PowerSeries.coeff_mul] <;> apply Finset.sum_eq_zero <;> rintro ⟨i,j⟩ hij
  · have ij : i + j = n := Finset.mem_antidiagonal.mp hij
    rw [tail_vanish F norm r i (by omega), zero_mul]
  · have ij : i + j = n := Finset.mem_antidiagonal.mp hij
    rw [tail_vanish F norm r j (by omega), mul_zero]

private noncomputable def polyWeight (n : ℕ) (f : ℕ → ℂ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (n + 1), binomPoly r * Polynomial.C (f r)

private theorem polyWeight_eval (m n : ℕ) (f : ℕ → ℂ) :
    (polyWeight n f).eval (m : ℂ) = ∑ r ∈ Finset.range (n + 1), (m.choose r : ℂ) * f r := by
  simp [polyWeight, Polynomial.eval_finsetSum, binom_eval]

private theorem binom_zero_linear : (binomPoly 0).coeff 1 = 0 := by
  have eq : binomPoly 0 = 1 := by simp [binomPoly]
  rw [eq, Polynomial.coeff_one]
  simp

private theorem polyWeight_linear (n : ℕ) (f : ℕ → ℂ) :
    (polyWeight n f).coeff 1 = ∑ r ∈ Finset.range n, ((-1 : ℂ) ^ r / (r + 1)) * f (r + 1) := by
  rw [polyWeight, Polynomial.finsetSum_coeff, Finset.sum_range_succ']
  simp [Polynomial.coeff_mul_C, binom_linear, binom_zero_linear]

private theorem cut_eval {A : Type*} [Ring A] [Algebra ℂ A] (F : PowerSeries A) (m n : ℕ)
    (L : PowerSeries A →ₗ[ℂ] ℂ) (zero : ∀ i, n < i → L ((F - 1) ^ i) = 0) :
    (polyWeight n (fun i => L ((F - 1) ^ i))).eval (m : ℂ) = L (F ^ m) := by
  rw [polyWeight_eval, binom_power F m, map_sum]
  simpa only [smul_eq_mul, map_smul] using cut_binom m n (fun i => L ((F - 1) ^ i)) zero

private noncomputable def prodWeight (n : ℕ) (f : ℕ → ℕ → ℂ) : Polynomial ℂ :=
  ∑ r ∈ Finset.range (n + 1), binomPoly r * polyWeight n (f r)

private theorem polyWeight_const (n : ℕ) (f : ℕ → ℂ) :
    (polyWeight n f).coeff 0 = f 0 := by
  simp [polyWeight, binom_const, ite_mul]

private theorem prodWeight_linear (n : ℕ) (f : ℕ → ℕ → ℂ) :
    (prodWeight n f).coeff 1 = (polyWeight n (fun r => f r 0)).coeff 1 +
      (polyWeight n (f 0)).coeff 1 := by
  rw [prodWeight, Polynomial.finsetSum_coeff, polyWeight_linear n (fun r => f r 0)]
  simp only [Polynomial.mul_coeff_one, polyWeight_const, binom_const, Finset.sum_add_distrib]
  rw [Finset.sum_range_succ' (f := fun x => (binomPoly x).coeff 1 * f x 0)]
  simp [binom_linear, binom_zero_linear, ite_mul, add_comm]

private noncomputable def applyCoeff {A : Type*} [Ring A] [Algebra ℂ A]
    (l : A →ₗ[ℂ] ℂ) (n : ℕ) : PowerSeries A →ₗ[ℂ] ℂ where
  toFun F := l (PowerSeries.coeff n F)
  map_add' _ _ := by simp
  map_smul' _ _ := by simp

private theorem prodWeight_eval {A : Type*} [Ring A] [Algebra ℂ A] (F G : PowerSeries A)
    (nF : PowerSeries.coeff 0 F = 1) (nG : PowerSeries.coeff 0 G = 1)
    (l : A →ₗ[ℂ] ℂ) (n m : ℕ) :
    (prodWeight n (fun r s => l (PowerSeries.coeff n ((F - 1) ^ r * (G - 1) ^ s)))).eval (m : ℂ) =
    l (PowerSeries.coeff n (F ^ m * G ^ m)) := by
  let L := applyCoeff l n
  let mul := LinearMap.mul ℂ (PowerSeries A)
  have inner (r : ℕ) :
      (polyWeight n (fun s => l (PowerSeries.coeff n ((F - 1) ^ r * (G - 1) ^ s)))).eval (m : ℂ) =
      L ((F - 1) ^ r * G ^ m) := by
    refine cut_eval G m n (L.comp (mul ((F - 1) ^ r))) ?_
    intro s hs
    change l (PowerSeries.coeff n ((F - 1) ^ r * (G - 1) ^ s)) = 0
    rw [(tail_mul_vanish G _ nG s n hs).2, map_zero]
  rw [prodWeight, Polynomial.eval_finsetSum]
  simp only [Polynomial.eval_mul, binom_eval, inner]
  have outer := cut_eval F m n (L.comp (mul.flip (G ^ m))) (fun r hr => by
    change l (PowerSeries.coeff n ((F - 1) ^ r * G ^ m)) = 0
    rw [(tail_mul_vanish F _ nF r n hr).1, map_zero])
  rw [polyWeight_eval] at outer
  exact outer

/-- Two commuting series with unit constant coefficient have additive logarithmic
coefficients, even when individual coefficients of a single factor fail to commute. -/
theorem finiteLogCoeff_mul {A : Type*} [Ring A] [Algebra ℂ A] (F G : PowerSeries A)
    (nF : PowerSeries.coeff 0 F = 1) (nG : PowerSeries.coeff 0 G = 1)
    (comm : Commute F G) (n : ℕ) :
    finiteLogCoeff (F * G) n = finiteLogCoeff F n + finiteLogCoeff G n := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro l
  let L := applyCoeff l n
  let P := polyWeight n (fun r => L ((F * G - 1) ^ r))
  let f (r s : ℕ) := l (PowerSeries.coeff n ((F - 1) ^ r * (G - 1) ^ s))
  have norm : PowerSeries.coeff 0 (F * G) = 1 := by
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at nF
    rw [PowerSeries.coeff_zero_eq_constantCoeff_apply] at nG
    simp [nF, nG]
  -- Interpolate (FG)^m = F^m G^m at all natural exponents. The linear
  -- coefficients of the two complex polynomials give the desired logarithms.
  have poly : P = prodWeight n f := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine (Set.infinite_range_of_injective (Nat.cast_injective (R := ℂ))).mono ?_
    rintro _ ⟨m,rfl⟩
    change P.eval (m : ℂ) = (prodWeight n f).eval (m : ℂ)
    rw [prodWeight_eval F G nF nG l n m]
    have lhs := cut_eval (F * G) m n L (fun r hr => by
      change l (PowerSeries.coeff n ((F * G - 1) ^ r)) = 0
      rw [tail_vanish _ norm r n hr, map_zero])
    exact lhs.trans (congrArg L (comm.mul_pow m))
  have line := congrArg (fun p : Polynomial ℂ => p.coeff 1) poly
  change (polyWeight _ _).coeff 1 = (prodWeight n f).coeff 1 at line
  rw [prodWeight_linear] at line
  simp only [polyWeight_linear, f, L, applyCoeff, LinearMap.coe_mk, AddHom.coe_mk, pow_zero, mul_one, one_mul] at line
  rw [map_sub, map_add, sub_eq_zero]
  simpa only [finiteLogCoeff, map_sum, map_smul, smul_eq_mul] using line


end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
