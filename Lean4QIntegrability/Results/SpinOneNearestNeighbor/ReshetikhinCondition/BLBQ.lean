module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Criteria.ReshetikhinCondition.Examples
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Magnetization
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reshetikhin condition for three periodic bilinear–biquadratic spin-one chains

In the magnetic basis let `P` swap the sites and let `E` be three times the singlet
projector. The ULS, pure biquadratic and TB densities are `2t (B - I/3)` with
`B = P, E, 2E - P` respectively. The scalar shift cancels in the commutators.
We keep it in the identity generating the Hamiltonian at every ring size.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition

noncomputable section

private abbrev Bond := Op (Fin 3) (Fin 2)
private abbrev Triple := Op (Fin 3) (Fin 3)

/-- The coefficients of the unnormalized singlet in the order `+, 0, -`. -/
private def form : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, 0, 1; 0, -1, 0; 1, 0, 0]

private def singlet : Bond :=
  Matrix.of fun s u => form (s 0) (s 1) * form (u 0) (u 1)

/-- The two-leg spin table gives the full BLBQ density at unit quadrupole coupling. -/
private theorem blbq_entry (x : ℝ) (i k j l : Fin 3) :
    bondCoeff (blbqExchange x 1) i k j l =
      ((x : ℂ) + 1) * (if k = j ∧ i = l then 1 else 0) +
      (1 - (x : ℂ)) * (form i k * form j l) -
      (2 / 3 : ℂ) * (if i = j ∧ k = l then 1 else 0) := by
  have sq : spinAmplitude ^ 2 = (1 / 2 : ℂ) := by
    rw [spinAmplitude, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [bondCoeff_rows, spinEntry_table]
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, blbqExchange, Matrix.diagonal_apply] <;>
    fin_cases k <;> fin_cases l <;>
    norm_num [form] <;> ring_nf <;> norm_num [sq, Complex.I_sq] <;> ring

private theorem density (p : Parameters) {x t : ℝ} (hp : p.K = t • blbqExchange x 1) :
    bondDensity p = (t : ℂ) • (((x : ℂ) + 1) • swapDensity 3 +
      (1 - (x : ℂ)) • singlet - (2 / 3 : ℂ) • (1 : Bond)) := by
  ext s u
  have eq : s = u ↔ s 0 = u 0 ∧ s 1 = u 1 := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl⟩
    · rintro ⟨h₀, h₁⟩
      funext i
      fin_cases i <;> assumption
  calc
    _ = (t : ℂ) * bondCoeff (blbqExchange x 1) (s 0) (s 1) (u 0) (u 1) := by
      simp only [bondDensity, bondCoeff, hp, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
        Complex.ofReal_mul, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Finset.mul_sum, mul_assoc]
    _ = _ := by
      rw [blbq_entry]
      simp only [Matrix.smul_apply, smul_eq_mul, Matrix.sub_apply, Matrix.add_apply,
        swapDensity, singlet, Matrix.of_apply, Matrix.one_apply, eq]

private theorem generates (p : Parameters) (hv : p.v = 0) :
    IsBondDensity (periodic.family p) (bondDensity p) := by
  refine ⟨bondDensity_isHermitian p, ?_⟩
  intro N _ hN
  have off (j : Fin N) : Op.site (potential p) j = 0 := by
    ext s u
    rw [Op.site, Op.tensor_apply, Matrix.zero_apply]
    refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
    simp [potential, hv]
  change Chain.translationSum .periodic hN (bondDensity p) = hamiltonian .periodic p N
  simp [hamiltonian, hN, off]

/-- A scalar shift drops out of both commutators. Scaling the density scales the witness cubically. -/
private theorem affine {B K : Bond} (h : LocalIdentity B K) (a b : ℂ) :
    LocalIdentity (a • B + b • (1 : Bond)) (a ^ 3 • K) := by
  have left (X Y : Triple) (c : ℂ) : ⁅a • X + c • (1 : Triple), Y⁆ = a • ⁅X, Y⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      add_sub_add_right_eq_sub, smul_sub]
  have right (X Y : Triple) (c : ℂ) : ⁅X, a • Y + c • (1 : Triple)⁆ = a • ⁅X, Y⁆ := by
    simp only [Ring.lie_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, one_mul, mul_one,
      add_sub_add_right_eq_sub, smul_sub]
  have scale (X Y : Triple) : ⁅X, a • Y⁆ = a • ⁅X, Y⁆ := by
    simp only [Ring.lie_def, mul_smul_comm, smul_mul_assoc, smul_sub]
  unfold LocalIdentity leftBond rightBond at h ⊢
  simp only [Op.embed_add, Op.embed_smul, Op.embed_one]
  rw [add_add_add_comm, ← smul_add, ← add_smul, left, left, right, scale, scale, h]
  simp only [pow_succ, pow_zero, one_mul, mul_smul, smul_sub]

/-- Lift a single local identity to every nonzero real scale, including both signs. -/
private theorem claim_of_exchange (x : ℝ) (B K : Bond)
    (hB : ((x : ℂ) + 1) • swapDensity 3 + (1 - (x : ℂ)) • singlet = (2 : ℂ) • B)
    (h : LocalIdentity B K) :
    Claim periodic criterion (fun (p : Parameters) =>
      ∃ t : ℝ, t ≠ 0 ∧ p.K = t • blbqExchange x 1 ∧ p.v = 0) where
  nonempty := ⟨⟨blbqExchange x 1, 0⟩, 1, one_ne_zero, by simp, rfl⟩
  applicable (p : Parameters) hp := by
    obtain ⟨_, _, _, hv⟩ := hp
    exact ⟨show 2 ≤ 3 by decide, fun m => ⟨max 2 m, le_max_left 2 m, le_max_right 2 m⟩,
      bondDensity p, generates p hv⟩
  satisfies (p : Parameters) hp := by
    obtain ⟨t, _, hK, hv⟩ := hp
    refine ⟨bondDensity p, generates p hv, ((t : ℂ) * 2) ^ 3 • K, ?_⟩
    rw [density p hK, hB, smul_sub, smul_smul, smul_smul, sub_eq_add_neg, ← neg_smul]
    exact affine h _ _

/-- Uimin–Lai–Sutherland. -/
public theorem periodicULS : Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.uls :=
  claim_of_exchange 1 (swapDensity 3) _ (by norm_num) (swap_localIdentity 3)

/-! ### Singlet contractions on three sites

The subscripts on `pair` number the sites from 1 to 3. A contraction leaves
the third spin index free, as in `E₁₂ |i,j,k⟩ = form i j • pair₁₂ k`.
The equal-pair and crossing rules below then evaluate successive contractions.
-/

open scoped Matrix

private abbrev State := (Fin 3 → Fin 3) → ℂ
private def ket (i j k : Fin 3) : State := Pi.single ![i, j, k] 1
private def pair₁₂ (k : Fin 3) : State := ket 0 2 k - ket 1 1 k + ket 2 0 k
private def pair₂₃ (i : Fin 3) : State := ket i 0 2 - ket i 1 1 + ket i 2 0

private theorem columns {X Y : Triple}
    (h : ∀ i j k, X *ᵥ ket i j k = Y *ᵥ ket i j k) : X = Y := by
  apply Matrix.ext_of_mulVec_single
  intro s
  have hs : ![s 0, s 1, s 2] = s := by funext j; fin_cases j <;> rfl
  simpa only [ket, hs] using h (s 0) (s 1) (s 2)

private theorem ket_apply (i j k : Fin 3) (s : Fin 3 → Fin 3) :
    ket i j k s = if s 0 = i ∧ s 1 = j ∧ s 2 = k then 1 else 0 := by
  have h : s = ![i, j, k] ↔ s 0 = i ∧ s 1 = j ∧ s 2 = k := by
    constructor
    · rintro rfl
      exact ⟨rfl, rfl, rfl⟩
    · rintro ⟨hi, hj, hk⟩
      funext a
      fin_cases a
      · exact hi
      · exact hj
      · exact hk
  simp only [ket, Pi.single_apply, h]

private theorem leftE (i j k : Fin 3) :
    leftBond singlet *ᵥ ket i j k = form i j • pair₁₂ k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply, Pi.smul_apply]
  change (if s 2 = k then form (s 0) (s 1) * form i j else 0) = form i j * pair₁₂ k s
  simp only [pair₁₂, Pi.add_apply, Pi.sub_apply, ket_apply]
  generalize s 0 = a, s 1 = b
  by_cases h : s 2 = k
  · fin_cases a <;> fin_cases b <;> simp [h, form]
  · simp [h]

private theorem rightE (i j k : Fin 3) :
    rightBond singlet *ᵥ ket i j k = form j k • pair₂₃ i := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply, Pi.smul_apply]
  change (if s 0 = i then form (s 1) (s 2) * form j k else 0) = form j k * pair₂₃ i s
  simp only [pair₂₃, Pi.add_apply, Pi.sub_apply, ket_apply]
  generalize s 1 = a, s 2 = b
  by_cases h : s 0 = i
  · fin_cases a <;> fin_cases b <;> simp [h, form]
  · simp [h]

private theorem leftE_same (k : Fin 3) :
    leftBond singlet *ᵥ pair₁₂ k = (3 : ℂ) • pair₁₂ k := by
  conv_lhs => rw [pair₁₂]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, leftE]
  norm_num [form]
  module

private theorem rightE_same (i : Fin 3) :
    rightBond singlet *ᵥ pair₂₃ i = (3 : ℂ) • pair₂₃ i := by
  conv_lhs => rw [pair₂₃]
  simp only [Matrix.mulVec_add, Matrix.mulVec_sub, rightE]
  norm_num [form]
  module

private theorem leftE_cross (i : Fin 3) :
    leftBond singlet *ᵥ pair₂₃ i = pair₁₂ i := by
  fin_cases i <;> simp [pair₂₃, Matrix.mulVec_add, Matrix.mulVec_sub, leftE, form]

private theorem rightE_cross (k : Fin 3) :
    rightBond singlet *ᵥ pair₁₂ k = pair₂₃ k := by
  fin_cases k <;> simp [pair₁₂, Matrix.mulVec_add, Matrix.mulVec_sub, rightE, form]

private theorem left_smul (a : ℂ) (X : Bond) :
    leftBond (a • X) = a • leftBond X := Op.embed_smul _ _ _

private theorem right_smul (a : ℂ) (X : Bond) :
    rightBond (a • X) = a • rightBond X := Op.embed_smul _ _ _

/-- The equal-pair and crossing rules implement the Temperley–Lieb relations at loop value 3. -/
private theorem singlet_identity : LocalIdentity singlet ((2 : ℂ) • singlet) := by
  rw [LocalIdentity, left_smul, right_smul]
  apply columns
  intro i j k
  simp only [Ring.lie_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    leftE, rightE, leftE_same, rightE_same, leftE_cross, rightE_cross]
  module

/-- Pure biquadratic exchange. -/
public theorem periodicPureBiquadratic :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.pureBiquadratic :=
  claim_of_exchange (-1) singlet _ (by norm_num) singlet_identity

/-! ### The Takhtajan–Babujian combination -/

private def pair₁₃ (j : Fin 3) : State := ket 0 j 2 - ket 1 j 1 + ket 2 j 0

private theorem leftP (i j k : Fin 3) :
    leftBond (swapDensity 3) *ᵥ ket i j k = ket j i k := by
  funext s
  rw [ket_apply, ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  change (if s 2 = k then (if s 1 = i ∧ s 0 = j then (1 : ℂ) else 0) else 0) = _
  by_cases hi : s 1 = i <;> by_cases hj : s 0 = j <;> by_cases hk : s 2 = k <;>
    simp [hi, hj, hk]

private theorem rightP (i j k : Fin 3) :
    rightBond (swapDensity 3) *ᵥ ket i j k = ket i k j := by
  funext s
  rw [ket_apply, ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  change (if s 0 = i then (if s 2 = j ∧ s 1 = k then (1 : ℂ) else 0) else 0) = _
  by_cases hi : s 0 = i <;> by_cases hj : s 2 = j <;> by_cases hk : s 1 = k <;>
    simp [hi, hj, hk]

private theorem leftP₁₂ (i : Fin 3) : leftBond (swapDensity 3) *ᵥ pair₁₂ i = pair₁₂ i := by
  simp only [pair₁₂, Matrix.mulVec_add, Matrix.mulVec_sub, leftP]
  abel

private theorem leftP₂₃ (i : Fin 3) : leftBond (swapDensity 3) *ᵥ pair₂₃ i = pair₁₃ i := by
  simp only [pair₂₃, pair₁₃, Matrix.mulVec_add, Matrix.mulVec_sub, leftP]

private theorem leftP₁₃ (i : Fin 3) : leftBond (swapDensity 3) *ᵥ pair₁₃ i = pair₂₃ i := by
  simp only [pair₁₃, pair₂₃, Matrix.mulVec_add, Matrix.mulVec_sub, leftP]

private theorem rightP₁₂ (i : Fin 3) : rightBond (swapDensity 3) *ᵥ pair₁₂ i = pair₁₃ i := by
  simp only [pair₁₂, pair₁₃, Matrix.mulVec_add, Matrix.mulVec_sub, rightP]

private theorem rightP₂₃ (i : Fin 3) : rightBond (swapDensity 3) *ᵥ pair₂₃ i = pair₂₃ i := by
  simp only [pair₂₃, Matrix.mulVec_add, Matrix.mulVec_sub, rightP]
  abel

private theorem rightP₁₃ (i : Fin 3) : rightBond (swapDensity 3) *ᵥ pair₁₃ i = pair₁₂ i := by
  simp only [pair₁₃, pair₁₂, Matrix.mulVec_add, Matrix.mulVec_sub, rightP]

private theorem leftE₁₃ (i : Fin 3) : leftBond singlet *ᵥ pair₁₃ i = pair₁₂ i := by
  fin_cases i <;> simp [pair₁₃, Matrix.mulVec_add, Matrix.mulVec_sub, leftE, form]

private theorem rightE₁₃ (i : Fin 3) : rightBond singlet *ᵥ pair₁₃ i = pair₂₃ i := by
  fin_cases i <;> simp [pair₁₃, Matrix.mulVec_add, Matrix.mulVec_sub, rightE, form]

private theorem form_symm (i j : Fin 3) : form i j = form j i := by
  fin_cases i <;> fin_cases j <;> rfl

/-- For the TB density the mixed terms leave the witness `12E - 2P`.
The singlet on sites 1 and 3 cancels from the final expression. -/
private theorem tb_identity :
    LocalIdentity ((2 : ℂ) • singlet - swapDensity 3)
      ((12 : ℂ) • singlet - (2 : ℂ) • swapDensity 3) := by
  have ls (X Y : Bond) : leftBond (X - Y) = leftBond X - leftBond Y := Op.embed_sub _ _ _
  have rs (X Y : Bond) : rightBond (X - Y) = rightBond X - rightBond Y := Op.embed_sub _ _ _
  simp only [LocalIdentity, ls, rs, left_smul, right_smul]
  apply columns
  intro i j k
  simp only [Ring.lie_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
    leftE, rightE, leftE_same, rightE_same, leftE_cross, rightE_cross, leftE₁₃, rightE₁₃,
    leftP, rightP, leftP₁₂, leftP₁₃, leftP₂₃, rightP₁₂, rightP₁₃, rightP₂₃, form_symm]
  module

/-- Takhtajan–Babujian. -/
public theorem periodicTB : Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.tb :=
  claim_of_exchange (-3) ((2 : ℂ) • singlet - swapDensity 3) _ (by norm_num; module) tb_identity

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
