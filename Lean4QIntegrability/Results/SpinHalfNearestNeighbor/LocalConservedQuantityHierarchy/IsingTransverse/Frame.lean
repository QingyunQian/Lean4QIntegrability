module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Charges
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Reduction
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! Reduction of the basis-independent subdomain `isingTransverse` to fixed coordinate axes.

A symmetric rank-one exchange is `J = v vᵀ / d` for a column `v` of `J`, and the subdomain says
that the field `b` is nonzero and orthogonal to `v`. With `P = v·σ / |v|`, `R = b·σ / |b|` and
`T = i R P`, the three matrices are Hermitian and one change of the on-site basis turns them
into Z, X and Y. The Hamiltonian becomes the transverse-field Ising chain in fixed axes, and
the charge built from `P`, `R`, `T` becomes the charge of `Charges`. The charge is defined in
the original basis because the change of basis need not be unitary. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

/-- The parameters behind the subdomain: `J = v vᵀ / d` and a nonzero field orthogonal
to `v`. -/
theorem isingTransverse_decompose {p : Parameters} (hp : isingTransverse p) :
    ∃ (d : ℝ) (v : Fin 3 → ℝ), d ≠ 0 ∧ 0 < v ⬝ᵥ v ∧ 0 < p.b ⬝ᵥ p.b ∧ v ⬝ᵥ p.b = 0 ∧
      ∀ k l, p.J k l = v k * v l / d := by
  obtain ⟨symm, rank, perp, bne⟩ := hp
  have minors := rank_le_one_iff_minors.mp rank.le
  have sym := symmetric_iff_entries.mp symm
  obtain ⟨i, j, hij⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
  have hd : p.J j j ≠ 0 := by
    intro z
    have e := minors i j i j
    rw [z, mul_zero, sym j i] at e
    exact hij (mul_self_eq_zero.mp e.symm)
  obtain ⟨v, hv⟩ : ∃ v : Fin 3 → ℝ, ∀ k, v k = p.J k j := ⟨_, fun _ => rfl⟩
  have hJ (k l : Fin 3) : p.J k l = v k * v l / p.J j j := by
    rw [eq_div_iff hd, hv, hv]
    have e := minors k j l j
    rw [sym j l] at e
    exact e
  have vv : 0 < v ⬝ᵥ v :=
    lt_of_lt_of_le (mul_self_pos.mpr (hv j ▸ hd))
      (Finset.single_le_sum (f := fun k => v k * v k) (fun k _ => mul_self_nonneg (v k))
        (Finset.mem_univ j))
  have orth : v ⬝ᵥ p.b = 0 := by
    have e := (fieldPerpImage_iff_columns p).mp perp j
    simp only [dotProduct, Fin.sum_univ_three, hv]
    linear_combination e
  have bb : 0 < p.b ⬝ᵥ p.b :=
    lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg (p.b k))
      fun e => bne (dotProduct_self_eq_zero.mp e.symm)
  exact ⟨p.J j j, v, hd, vv, bb, orth, hJ⟩

theorem spin_isHermitian (v : Fin 3 → ℝ) : (spin v).IsHermitian := by
  rw [Matrix.IsHermitian, spin, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun α _ => ?_
  rw [Matrix.conjTranspose_smul, (Pauli.matrix_isHermitian _).eq, Complex.star_def,
    Complex.conj_ofReal]

private theorem I_smul_X_mul_Z :
    Complex.I • (Pauli.X.matrix * Pauli.Z.matrix) = Pauli.Y.matrix := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Pauli.matrix]

/-- In the basis adapted to the exchange axis and the field, the registered Hamiltonian is the
transverse-field Ising chain in fixed axes, and the Hermitian matrices `P`, `R`, `T` along the
exchange axis, the field and the third direction become Z, X and Y. -/
theorem exists_transverse_frame {p : Parameters} (hp : isingTransverse p) :
    ∃ (S S' P R T : Matrix (Fin 2) (Fin 2) ℂ) (q : AxisParameters), S * S' = 1 ∧ q.J ≠ 0 ∧
      q.h = 0 ∧ P.IsHermitian ∧ R.IsHermitian ∧ T.IsHermitian ∧ S * P * S' = Pauli.Z.matrix ∧
      S * R * S' = Pauli.X.matrix ∧ S * T * S' = Pauli.Y.matrix ∧ ∀ N, 2 ≤ N →
        conj S S' (hamiltonian .periodic p N) = axisHamiltonian .periodic q N := by
  obtain ⟨d, v, hd, vv, bb, orth, hJ⟩ := isingTransverse_decompose hp
  let a := Real.sqrt (v ⬝ᵥ v)
  let c := Real.sqrt (p.b ⬝ᵥ p.b)
  have ha : 0 < a := Real.sqrt_pos.mpr vv
  have hc : 0 < c := Real.sqrt_pos.mpr bb
  have aa : (a : ℂ) * a = ((v ⬝ᵥ v : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt vv.le
  have cc : (c : ℂ) * c = ((p.b ⬝ᵥ p.b : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt bb.le
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have unitP : ((a : ℂ)⁻¹ • spin v) * ((a : ℂ)⁻¹ • spin v) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, spin_mul_self, smul_smul, smul_smul, ← aa]
    field_simp
    exact one_smul _ _
  have unitR : ((c : ℂ)⁻¹ • spin p.b) * ((c : ℂ)⁻¹ • spin p.b) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, spin_mul_self, smul_smul, smul_smul, ← cc]
    field_simp
    exact one_smul _ _
  have anti : ((a : ℂ)⁻¹ • spin v) * ((c : ℂ)⁻¹ • spin p.b) =
      -(((c : ℂ)⁻¹ • spin p.b) * ((a : ℂ)⁻¹ • spin v)) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, spin_anticomm orth,
      smul_neg, smul_neg, smul_comm]
  obtain ⟨S, S', inv, toZ, toX⟩ := exists_frame unitP unitR anti
  have inv' : S' * S = 1 := mul_eq_one_comm.mp inv
  have conjV : S * spin v * S' = (a : ℂ) • Pauli.Z.matrix := by
    rw [← toZ, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ha', one_smul]
  have conjB : S * spin p.b * S' = (c : ℂ) • Pauli.X.matrix := by
    rw [← toX, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have conjBond : conj S S' (bondDensity p) =
      ((a * a / d : ℝ) : ℂ) • Op.tensor ![Pauli.Z.matrix, Pauli.Z.matrix] := by
    have pair : (fun i => S * ![spin v, spin v] i * S') =
        ![(a : ℂ) • Pauli.Z.matrix, (a : ℂ) • Pauli.Z.matrix] := by
      funext i
      fin_cases i <;> simp [conjV]
    rw [bondDensity_eq hJ, conj_smul, conj_tensor, pair, tensor_pair_smul, smul_smul]
    congr 1
    push_cast
    ring
  have real_smul (r : ℝ) (w : Fin 3 → ℝ) : (((r : ℂ)⁻¹) • spin w).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, (spin_isHermitian w).eq, star_inv₀,
      Complex.star_def, Complex.conj_ofReal]
  have hermT : (Complex.I • (((c : ℂ)⁻¹ • spin p.b) * ((a : ℂ)⁻¹ • spin v))).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
      (real_smul a v).eq, (real_smul c p.b).eq, anti, Complex.star_def, Complex.conj_I, smul_neg,
      neg_smul, neg_neg]
  have toY : S * (Complex.I • (((c : ℂ)⁻¹ • spin p.b) * ((a : ℂ)⁻¹ • spin v))) * S' =
      Pauli.Y.matrix := by
    have insert : S * (((c : ℂ)⁻¹ • spin p.b) * ((a : ℂ)⁻¹ • spin v)) * S' =
        (S * ((c : ℂ)⁻¹ • spin p.b) * S') * (S * ((a : ℂ)⁻¹ • spin v) * S') := by
      simp only [mul_assoc]
      rw [← mul_assoc S' S, inv', one_mul]
    rw [Matrix.mul_smul, Matrix.smul_mul, insert, toX, toZ, I_smul_X_mul_Z]
  refine ⟨S, S', _, _, _, ⟨-(a * a / d), -c, 0⟩, inv, ?_, rfl, real_smul a v, real_smul c p.b,
    hermT, toZ, toX, toY, fun N hN => ?_⟩
  · exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ha.ne' ha.ne') hd)
  · have expand : hamiltonian .periodic p N =
        ∑ j : Fin N, Op.embed (Chain.shift j hN) (bondDensity p) +
          ∑ j : Fin N, Op.site (spin p.b) j := by
      simp only [hamiltonian, hN, ↓reduceDIte, Chain.translationSum, Boundary.starts, field_eq]
    rw [expand]
    simp only [conj_add, conj_sum, conj_embed inv, conj_site inv, conjBond, conjB,
      Op.embed_smul, embed_pair hN, site_smul, axisHamiltonian, Chain.productSum,
      Boundary.starts, productAt_one, Finset.smul_sum, Complex.ofReal_neg, neg_neg,
      Complex.ofReal_zero, neg_zero, zero_smul, Finset.sum_const_zero, add_zero]

/-! ### The charge in a general basis -/

/-- The charge density `P R ⋯ R T - T R ⋯ R P` on `n + 1` sites. -/
def frameDensity (P R T : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) : Op (Fin 2) (Fin (n + 1)) :=
  Op.tensor (fun i => if i.val = 0 then P else if i.val = n then T else R)
    - Op.tensor (fun i => if i.val = 0 then T else if i.val = n then P else R)

theorem frameDensity_pauli (n : ℕ) :
    frameDensity Pauli.Z.matrix Pauli.X.matrix Pauli.Y.matrix n = chargeDensity n := by
  unfold frameDensity chargeDensity PauliWord.matrix PauliString.toOp ends
  congr 2 <;> funext i <;> split_ifs <;> rfl

theorem conj_frameDensity (S S' P R T : Matrix (Fin 2) (Fin 2) ℂ) (n : ℕ) :
    conj S S' (frameDensity P R T n) =
      frameDensity (S * P * S') (S * R * S') (S * T * S') n := by
  have sub (A C : Op (Fin 2) (Fin (n + 1))) : conj S S' (A - C) = conj S S' A - conj S S' C := by
    simp only [conj, mul_sub, sub_mul]
  rw [frameDensity, sub, conj_tensor, conj_tensor, frameDensity]
  congr 2 <;> funext i <;> split_ifs <;> rfl

theorem frameDensity_isHermitian {P R T : Matrix (Fin 2) (Fin 2) ℂ} (hP : P.IsHermitian)
    (hR : R.IsHermitian) (hT : T.IsHermitian) (n : ℕ) : (frameDensity P R T n).IsHermitian := by
  apply Matrix.IsHermitian.sub <;>
  · rw [Matrix.IsHermitian, Op.tensor_conjTranspose]
    congr 1
    funext i
    split_ifs
    · first | exact hP.eq | exact hT.eq
    · first | exact hP.eq | exact hT.eq
    · exact hR.eq

/-- The charge of order `n` on a ring of `N` sites, in a general basis. -/
def frameCharge (P R T : Matrix (Fin 2) (Fin 2) ℂ) (N n : ℕ) (h : n + 1 ≤ N) :
    Op (Fin 2) (Fin N) :=
  Chain.translationSum .periodic h (frameDensity P R T n)

/-- The change of basis that turns `P`, `R`, `T` into Z, X, Y turns the charge into the one
in fixed axes. -/
theorem conj_frameCharge {S S' P R T : Matrix (Fin 2) (Fin 2) ℂ} (inv : S * S' = 1)
    (toZ : S * P * S' = Pauli.Z.matrix) (toX : S * R * S' = Pauli.X.matrix)
    (toY : S * T * S' = Pauli.Y.matrix) {N n : ℕ} (h : n + 1 ≤ N) :
    conj S S' (frameCharge P R T N n h) = axisCharge N n h := by
  simp only [frameCharge, axisCharge, Chain.translationSum, conj_sum, conj_embed inv,
    conj_frameDensity, toZ, toX, toY, frameDensity_pauli]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse
