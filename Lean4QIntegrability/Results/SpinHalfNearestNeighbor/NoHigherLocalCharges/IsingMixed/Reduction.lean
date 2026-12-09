module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.AxisModel
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Conjugation
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Frame
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-! Reduction of the basis-independent subdomain `isingMixed` to fixed coordinate axes.

A symmetric rank-one exchange is `J = v vᵀ / d` for a column `v` of `J`, so each bond term is
`(v·σ) ⊗ (v·σ) / d`. The field splits as `b = β v + w` with `w ⟂ v`, and the subdomain says
exactly that `β ≠ 0` and `w ≠ 0`. The normalized matrices `v·σ` and `w·σ` are anticommuting
involutions. In the basis of `exists_frame` they are Z and X, and the Hamiltonian becomes the
mixed-field Ising chain with three nonzero real couplings. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Lean4QIntegrability.SpinHalfNearestNeighbor

/-- The single-site matrix `v·σ` of a real vector. -/
noncomputable def spin (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ α, (v α : ℂ) • (axis α).matrix

theorem spin_eq (v : Fin 3 → ℝ) :
    spin v = !![(v 2 : ℂ), v 0 - Complex.I * v 1; v 0 + Complex.I * v 1, -v 2] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [spin, axis, Pauli.matrix, Fin.sum_univ_three] <;> ring

theorem spin_mul_self (v : Fin 3 → ℝ) :
    spin v * spin v = ((v ⬝ᵥ v : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j
  · simp [spin_eq, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, dotProduct]
    linear_combination (-(v 1 : ℂ) ^ 2) * Complex.I_sq
  · simp [spin_eq, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [spin_eq, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [spin_eq, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, dotProduct]
    linear_combination (-(v 1 : ℂ) ^ 2) * Complex.I_sq

theorem spin_anticomm {v w : Fin 3 → ℝ} (h : v ⬝ᵥ w = 0) :
    spin v * spin w = -(spin w * spin v) := by
  have hc : (v 0 : ℂ) * w 0 + v 1 * w 1 + v 2 * w 2 = 0 := by
    have e : v 0 * w 0 + v 1 * w 1 + v 2 * w 2 = 0 := by
      simpa [dotProduct, Fin.sum_univ_three] using h
    exact_mod_cast e
  ext i j
  fin_cases i <;> fin_cases j
  · simp [spin_eq, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination 2 * hc - (2 * (v 1 : ℂ) * w 1) * Complex.I_sq
  · simp [spin_eq, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [spin_eq, Matrix.mul_apply, Fin.sum_univ_two]
    ring
  · simp [spin_eq, Matrix.mul_apply, Fin.sum_univ_two]
    linear_combination 2 * hc - (2 * (v 1 : ℂ) * w 1) * Complex.I_sq

theorem spin_decompose (β : ℝ) (v w : Fin 3 → ℝ) :
    spin (fun k => β * v k + w k) = (β : ℂ) • spin v + spin w := by
  simp only [spin, Fin.sum_univ_three, Complex.ofReal_add, Complex.ofReal_mul, add_smul,
    mul_smul, smul_add]
  abel

section Site

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem site_apply (A : Matrix (Fin 2) (Fin 2) ℂ) (i : ι) (s t : ι → Fin 2) :
    Op.site A i s t = A (s i) (t i) *
      ∏ l ∈ Finset.univ.erase i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (s l) (t l) := by
  rw [Op.site, Op.tensor_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    Function.update_self]
  congr 1
  exact Finset.prod_congr rfl fun l hl => by
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hl)]

theorem site_add (A B : Matrix (Fin 2) (Fin 2) ℂ) (i : ι) :
    Op.site (A + B) i = Op.site A i + Op.site B i := by
  ext s t
  simp only [site_apply, Matrix.add_apply, add_mul]

theorem site_smul (c : ℂ) (A : Matrix (Fin 2) (Fin 2) ℂ) (i : ι) :
    Op.site (c • A) i = c • Op.site A i := by
  ext s t
  simp only [site_apply, Matrix.smul_apply, smul_eq_mul, mul_assoc]

end Site

/-- The uniform field term is the sum of `b·σ` over the sites. -/
theorem field_eq (b : Fin 3 → ℝ) (N : ℕ) :
    ∑ α, (b α : ℂ) • ∑ j, Op.site (axis α).matrix (j : Fin N) = ∑ j, Op.site (spin b) j := by
  simp only [spin, Fin.sum_univ_three, site_add, site_smul, Finset.smul_sum,
    Finset.sum_add_distrib]

/-- A rank-one symmetric exchange gives a product bond term. -/
theorem bondDensity_eq {p : Parameters} {d : ℝ} {v : Fin 3 → ℝ}
    (hJ : ∀ k l, p.J k l = v k * v l / d) :
    bondDensity p = ((d : ℂ)⁻¹) • Op.tensor ![spin v, spin v] := by
  ext s t
  simp only [bondDensity, PauliString.toOp, spin, Fin.sum_univ_three, Fin.prod_univ_two,
    Matrix.add_apply, Matrix.smul_apply, Op.tensor_apply, smul_eq_mul, hJ,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.ofReal_div, Complex.ofReal_mul]
  ring

theorem tensor_pair_smul (a c : ℂ) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.tensor ![a • A, c • B] = (a * c) • Op.tensor ![A, B] := by
  ext s t
  simp only [Op.tensor_apply, Fin.prod_univ_two, Matrix.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-- On a ring of at least two sites, an embedded product bond is the product-form term. -/
theorem embed_pair {N : ℕ} (h : 2 ≤ N) (j : Fin N) (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    Op.embed (Chain.shift j h) (Op.tensor ![A, B]) = Chain.productAt ![A, B] j := by
  have inj := (Chain.shift j h).injective
  have on₀ : Function.extend (Chain.shift j h) ![A, B] (fun _ => 1) j = A := by
    simpa using inj.extend_apply ![A, B] (fun _ => 1) 0
  have on₁ : Function.extend (Chain.shift j h) ![A, B] (fun _ => 1) (Chain.offset j 1) = B := by
    simpa using inj.extend_apply ![A, B] (fun _ => 1) 1
  have distinct : j ≠ Chain.offset j 1 := by
    simpa using inj.ne (by decide : (0 : Fin 2) ≠ 1)
  rw [embed_tensor]
  simp only [Chain.productAt, List.ofFn_succ, List.ofFn_zero, List.prod_cons, List.prod_nil,
    mul_one, Matrix.cons_val_zero, Fin.val_zero, Chain.offset_zero, Op.site, Op.tensor_mul]
  apply congrArg Op.tensor
  funext i
  by_cases h₀ : i = j
  · subst i
    simp [on₀, distinct]
  · by_cases h₁ : i = Chain.offset j 1
    · subst i
      simp [on₁, distinct.symm]
    · have off : i ∉ Set.range (Chain.shift j h) := by
        rintro ⟨a, rfl⟩
        fin_cases a
        · exact h₀ (by simp)
        · exact h₁ (by simp)
      simp [Function.extend_apply' _ _ _ off, h₀, h₁]

theorem productAt_one {N : ℕ} (A : Matrix (Fin 2) (Fin 2) ℂ) (j : Fin N) :
    Chain.productAt ![A] j = Op.site A j := by
  simp [Chain.productAt]

/-- The parameters behind the subdomain: `J = v vᵀ / d` and `b = β v + w` with `w ⟂ v`,
where neither the component along the exchange axis nor the one across it vanishes. -/
theorem isingMixed_decompose {p : Parameters} (hp : isingMixed p) :
    ∃ (d β : ℝ) (v w : Fin 3 → ℝ), d ≠ 0 ∧ β ≠ 0 ∧ 0 < v ⬝ᵥ v ∧ 0 < w ⬝ᵥ w ∧ v ⬝ᵥ w = 0 ∧
      (∀ k l, p.J k l = v k * v l / d) ∧ p.b = fun k => β * v k + w k := by
  obtain ⟨symm, rank, notIn, notPerp⟩ := hp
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
  obtain ⟨β, hβv⟩ : ∃ β : ℝ, β * (v ⬝ᵥ v) = p.b ⬝ᵥ v :=
    ⟨(p.b ⬝ᵥ v) / (v ⬝ᵥ v), div_mul_cancel₀ _ vv.ne'⟩
  obtain ⟨w, hw⟩ : ∃ w : Fin 3 → ℝ, ∀ k, w k = p.b k - β * v k := ⟨_, fun _ => rfl⟩
  have orth : v ⬝ᵥ w = 0 := by
    have e : v ⬝ᵥ w = p.b ⬝ᵥ v - β * (v ⬝ᵥ v) := by
      simp only [dotProduct, hw, Fin.sum_univ_three]
      ring
    rw [e, hβv, sub_self]
  have hβ : β ≠ 0 := by
    intro z
    have dot : p.b ⬝ᵥ v = 0 := by rw [← hβv, z, zero_mul]
    apply notPerp
    rw [fieldPerpImage_iff_columns]
    intro l
    have e : p.b 0 * p.J 0 l + p.b 1 * p.J 1 l + p.b 2 * p.J 2 l =
        (p.b ⬝ᵥ v) * v l / p.J j j := by
      rw [hJ 0 l, hJ 1 l, hJ 2 l]
      simp only [dotProduct, Fin.sum_univ_three]
      ring
    rw [e, dot, zero_mul, zero_div]
  have wne : w ≠ 0 := by
    intro z
    apply notIn
    rw [fieldInImage_iff_pivot p hd (fun k l => minors j k j l)]
    refine ⟨β, fun k => ?_⟩
    have e := congrFun z k
    rw [hw, hv] at e
    exact sub_eq_zero.mp e
  have ww : 0 < w ⬝ᵥ w :=
    lt_of_le_of_ne (Finset.sum_nonneg fun k _ => mul_self_nonneg (w k))
      fun e => wne (dotProduct_self_eq_zero.mp e.symm)
  refine ⟨p.J j j, β, v, w, hd, hβ, vv, ww, orth, hJ, funext fun k => ?_⟩
  rw [hw]
  ring

/-- In the basis adapted to the exchange axis and the transverse field component, the
registered Hamiltonian is the mixed-field Ising chain with three nonzero couplings. -/
theorem exists_axis_form {p : Parameters} (hp : isingMixed p) :
    ∃ (S S' : Matrix (Fin 2) (Fin 2) ℂ) (q : AxisParameters), S * S' = 1 ∧
      nonzeroCouplings q ∧ ∀ N, 2 ≤ N →
        conj S S' (hamiltonian .periodic p N) = axisHamiltonian .periodic q N := by
  obtain ⟨d, β, v, w, hd, hβ, vv, ww, orth, hJ, hb⟩ := isingMixed_decompose hp
  let a := Real.sqrt (v ⬝ᵥ v)
  let c := Real.sqrt (w ⬝ᵥ w)
  have ha : 0 < a := Real.sqrt_pos.mpr vv
  have hc : 0 < c := Real.sqrt_pos.mpr ww
  have aa : (a : ℂ) * a = ((v ⬝ᵥ v : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt vv.le
  have cc : (c : ℂ) * c = ((w ⬝ᵥ w : ℝ) : ℂ) := by
    exact_mod_cast Real.mul_self_sqrt ww.le
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
  have unitP : ((a : ℂ)⁻¹ • spin v) * ((a : ℂ)⁻¹ • spin v) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, spin_mul_self, smul_smul, smul_smul, ← aa]
    field_simp
    exact one_smul _ _
  have unitQ : ((c : ℂ)⁻¹ • spin w) * ((c : ℂ)⁻¹ • spin w) = 1 := by
    rw [Matrix.smul_mul, Matrix.mul_smul, spin_mul_self, smul_smul, smul_smul, ← cc]
    field_simp
    exact one_smul _ _
  have anti : ((a : ℂ)⁻¹ • spin v) * ((c : ℂ)⁻¹ • spin w) =
      -(((c : ℂ)⁻¹ • spin w) * ((a : ℂ)⁻¹ • spin v)) := by
    rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, spin_anticomm orth,
      smul_neg, smul_neg, smul_comm]
  obtain ⟨S, S', inv, toZ, toX⟩ := exists_frame unitP unitQ anti
  have conjV : S * spin v * S' = (a : ℂ) • Pauli.Z.matrix := by
    rw [← toZ, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ ha', one_smul]
  have conjW : S * spin w * S' = (c : ℂ) • Pauli.X.matrix := by
    rw [← toX, Matrix.mul_smul, Matrix.smul_mul, smul_smul, mul_inv_cancel₀ hc', one_smul]
  have conjB : S * spin p.b * S' =
      ((β * a : ℝ) : ℂ) • Pauli.Z.matrix + (c : ℂ) • Pauli.X.matrix := by
    rw [hb, spin_decompose, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, conjV, conjW,
      smul_smul, Complex.ofReal_mul]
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
  refine ⟨S, S', ⟨-(a * a / d), -c, -(β * a)⟩, inv, ⟨?_, ?_, ?_⟩, fun N hN => ?_⟩
  · exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero ha.ne' ha.ne') hd)
  · exact neg_ne_zero.mpr hc.ne'
  · exact neg_ne_zero.mpr (mul_ne_zero hβ ha.ne')
  · have expand : hamiltonian .periodic p N =
        ∑ j : Fin N, Op.embed (Chain.shift j hN) (bondDensity p) +
          ∑ j : Fin N, Op.site (spin p.b) j := by
      simp only [hamiltonian, hN, ↓reduceDIte, Chain.translationSum, Boundary.starts, field_eq]
    rw [expand]
    simp only [conj_add, conj_sum, conj_embed inv, conj_site inv, conjBond, conjB,
      Op.embed_smul, embed_pair hN, site_add, site_smul, axisHamiltonian, Chain.productSum,
      Boundary.starts, productAt_one, Finset.sum_add_distrib, Finset.smul_sum,
      Complex.ofReal_neg, neg_neg]
    abel

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
