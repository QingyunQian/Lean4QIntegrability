module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.ReshetikhinCondition
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Entries
import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.SplitBond
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Periodic Reshetikhin condition for `fkm1` and `izerginKorepin`

Both families satisfy the local Reshetikhin identity after clearing denominators
to integer polynomials:
- For `fkm1`, the split density `splitBond p` with no gradient satisfies the
  identity directly, reducing to a 12-entry quadratic polynomial bond in `t`.
- For `izerginKorepin`, adding the telescoping gradient `2 K₃₅ (Z₁ - Z₂)`
  eliminates the diagonal entries on `01, 10, 12, 21` and reduces `gauged p g`
  to an eight-weight oriented axial form `IKWeights` evaluated on integer
  polynomials in `u = exp η`, checked by sparse three-site column expansion.
-/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity LocalIdentity leftBond rightBond
  leftBond_apply rightBond_apply)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
  (State ket ket_apply all_three)
open Lean4QIntegrability.Results.XXZ.NoHigherLocalCharges.ZeroField (next)
open scoped Matrix

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

private theorem pair_eq_iff (x y : Fin 2 → Fin 3) :
    x = y ↔ x 0 = y 0 ∧ x 1 = y 1 := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨h0, h1⟩; funext i; fin_cases i <;> assumption

private theorem site_hermitian {A : Spin.Mat 2} (ha : A.IsHermitian) (i : Fin 2) :
    (Op.site A i).IsHermitian := by
  rw [Matrix.IsHermitian, Op.site, Op.tensor_conjTranspose]
  congr 1
  funext j
  by_cases h : j = i <;> simp [Function.update, h, ha.eq]

private theorem gauged_isBondDensity (p : Parameters) (g : ℝ) :
    IsBondDensity (periodic.family p) (gauged p g) := by
  constructor
  · have hv : (potential p).IsHermitian := by
      rw [Matrix.IsHermitian, potential, Matrix.conjTranspose_sum]
      exact Finset.sum_congr rfl fun i _ => by
        rw [Matrix.conjTranspose_smul, (generator_isHermitian i).eq,
          Complex.star_def, Complex.conj_ofReal]
    have hz : (Spin.sz 2).IsHermitian := generator_isHermitian 2
    change (gauged p g).IsHermitian
    simp only [Matrix.IsHermitian, gauged, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_smul, (bondDensity_isHermitian p).eq, (site_hermitian hv _).eq,
      (site_hermitian hz _).eq, Complex.star_def, Complex.conj_ofReal, map_div₀, map_one, map_ofNat]
  · intro N _ hN
    change Chain.translationSum .periodic hN (gauged p g) = hamiltonian .periodic p N
    have right (V : Spin.Mat 2) :
        ∑ j : Fin N, Op.site V (Chain.shift j hN (1 : Fin 2)) =
          ∑ j : Fin N, Op.site V j :=
      Equiv.sum_comp (next N) (fun j => Op.site V j)
    have left (V : Spin.Mat 2) (j : Fin N) :
        Op.site V (Chain.shift j hN (0 : Fin 2)) = Op.site V j := by
      rw [Chain.shift_apply, Fin.val_zero, Chain.offset_zero]
    simp only [hamiltonian, dite_eq_left hN, gauged, Chain.translationSum, Boundary.starts,
      Op.embed_add, Op.embed_sub, Op.embed_smul, embed_site, left,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.smul_sum, right,
      sub_self, smul_zero, add_zero]
    rw [← two_smul ℂ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_smul]

/-! ### Part 1: `fkm1` -/

private def fkmAct (t : ℂ) {X : Type} [Add X] [SMul ℂ X] (v : Fin 3 → Fin 3 → X) :
    Fin 3 → Fin 3 → X
  | 0, 0 => -(t ^ 2 + 2) • v 0 0
  | 0, 1 => (3 * t) • v 1 0
  | 0, 2 => (t ^ 2 - 1) • v 0 2 + (3 * t) • v 2 0
  | 1, 0 => (3 * t) • v 0 1 + (t ^ 2 - 1) • v 1 0
  | 1, 1 => (2 * t ^ 2 + 1) • v 1 1
  | 1, 2 => (3 * t) • v 2 1
  | 2, 0 => (3 * t) • v 0 2
  | 2, 1 => (3 * t) • v 1 2 + (t ^ 2 - 1) • v 2 1
  | 2, 2 => (2 * t ^ 2 + 1) • v 2 2

private def fkmWAct (t : ℂ) {X : Type} [Add X] [SMul ℂ X] (v : Fin 3 → Fin 3 → X) :
    Fin 3 → Fin 3 → X
  | 0, 0 => (-18 * t ^ 2 * (t ^ 2 + 2)) • v 0 0
  | 0, 1 => (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 1 0
  | 0, 2 => (18 * t ^ 2 * (t ^ 2 - 1)) • v 0 2 + (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 2 0
  | 1, 0 => (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 0 1 + (18 * t ^ 2 * (t ^ 2 - 1)) • v 1 0
  | 1, 1 => (18 * t ^ 2 * (2 * t ^ 2 + 1)) • v 1 1
  | 1, 2 => (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 2 1
  | 2, 0 => (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 0 2
  | 2, 1 => (6 * t * (t ^ 4 + 7 * t ^ 2 + 1)) • v 1 2 + (18 * t ^ 2 * (t ^ 2 - 1)) • v 2 1
  | 2, 2 => (18 * t ^ 2 * (2 * t ^ 2 + 1)) • v 2 2

private def fkmBond (t : ℂ) : Two :=
  Matrix.of fun s u => fkmAct t (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (u 0) (u 1)

private def fkmWitness (t : ℂ) : Two :=
  Matrix.of fun s u => fkmWAct t (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (u 0) (u 1)

private theorem fkm_left (t : ℂ) (i j k : Fin 3) :
    leftBond (fkmBond t) *ᵥ ket i j k = fkmAct t (fun a b => ket a b k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  fin_cases i <;> fin_cases j <;> by_cases h : s 2 = k <;>
    simp [fkmBond, fkmAct, ket_apply, h]

private theorem fkm_right (t : ℂ) (i j k : Fin 3) :
    rightBond (fkmBond t) *ᵥ ket i j k = fkmAct t (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  fin_cases j <;> fin_cases k <;> by_cases h : s 0 = i <;>
    simp [fkmBond, fkmAct, ket_apply, h]

private theorem fkmW_left (t : ℂ) (i j k : Fin 3) :
    leftBond (fkmWitness t) *ᵥ ket i j k = fkmWAct t (fun a b => ket a b k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  fin_cases i <;> fin_cases j <;> by_cases h : s 2 = k <;>
    simp [fkmWitness, fkmWAct, ket_apply, h]

private theorem fkmW_right (t : ℂ) (i j k : Fin 3) :
    rightBond (fkmWitness t) *ᵥ ket i j k = fkmWAct t (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  fin_cases j <;> fin_cases k <;> by_cases h : s 0 = i <;>
    simp [fkmWitness, fkmWAct, ket_apply, h]

set_option maxHeartbeats 800000 in
-- Expand 27 sparse three-site columns of the FKM1 double commutator.
private theorem fkm_columns (t : ℂ) (i j k : Fin 3) :
    (⁅leftBond (fkmBond t) + rightBond (fkmBond t),
        ⁅leftBond (fkmBond t), rightBond (fkmBond t)⁆⁆ -
      (rightBond (fkmWitness t) - leftBond (fkmWitness t))) *ᵥ ket i j k = 0 := by
  revert i j k
  apply all_three <;> apply all_three <;> apply all_three <;>
    simp only [Ring.lie_def, Matrix.add_mulVec, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      fkm_left, fkm_right, fkmW_left, fkmW_right, fkmAct, fkmWAct] <;>
    module

private theorem fkm_localIdentity (t : ℂ) : LocalIdentity (fkmBond t) (fkmWitness t) := by
  apply sub_eq_zero.mp
  apply Matrix.ext_of_mulVec_single
  intro s
  have hs : ![s 0, s 1, s 2] = s := by funext i; fin_cases i <;> rfl
  simpa only [ket, hs, Matrix.zero_mulVec] using fkm_columns t (s 0) (s 1) (s 2)

set_option maxHeartbeats 1200000 in
-- Reduce the 81 entries of splitBond for FKM1 against the polynomial form.
private theorem fkm_split_eq {p : Parameters} {t : ℝ} (ht : t ≠ 0)
    (hK : p.K = realBlocks (1 / 2) (1 / 2) 0 0 0 (1 / 2) (-1 / (6 * t)) (-t / 6) ((t + 1 / t) / 18))
    (hv : p.v = diagonalField (-(t + 1 / t) / 3) (-(t + 1 / t) / 9)) :
    splitBond p = (1 / (3 * (t : ℂ))) • fkmBond (t : ℂ) +
      (-(2 * (t : ℂ) ^ 2 - 1) / (9 * (t : ℂ))) • (1 : Two) := by
  have htC : (t : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  have sq : spinAmplitude ^ 2 = (1 / 2 : ℂ) := by
    rw [spinAmplitude, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext s u
  rw [split_entry, hK, hv, bondCoeff_rows, spinEntry_table]
  simp only [fkmBond, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul, pair_eq_iff]
  generalize s 0 = i, s 1 = k, u 0 = j, u 1 = l
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, realBlocks, diagonalField] <;>
    fin_cases k <;> fin_cases l <;>
    norm_num [fkmAct] <;>
    ring_nf <;>
    norm_num [sq, Complex.I_sq] <;>
    field_simp [htC]

public theorem periodicFKM1 :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.fkm1 where
  nonempty := ⟨⟨realBlocks (1 / 2) (1 / 2) 0 0 0 (1 / 2) (-1 / (6 * 1)) (-1 / 6) ((1 + 1 / 1) / 18),
    diagonalField (-(1 + 1 / 1) / 3) (-(1 + 1 / 1) / 9)⟩, 1, one_ne_zero, rfl, rfl⟩
  applicable p _ := split_applicable p
  satisfies p hp := by
    obtain ⟨t, ht, hK, hv⟩ := hp
    refine ⟨splitBond p, splitBond_generates p, (1 / (3 * (t : ℂ))) ^ 3 • fkmWitness (t : ℂ), ?_⟩
    rw [fkm_split_eq ht hK hv]
    exact lift_identity (fkm_localIdentity (t : ℂ)) _ _

/-! ### Part 2: `izerginKorepin` via abstract eight-weight sparse columns -/

private structure IKWeights where
  a : ℂ
  b₀ : ℂ
  b₂ : ℂ
  d : ℂ
  r : ℂ
  q₀ : ℂ
  q₂ : ℂ
  e : ℂ

namespace IKWeights

private def act (w : IKWeights) {X : Type} [Add X] [SMul ℂ X] (v : Fin 3 → Fin 3 → X) :
    Fin 3 → Fin 3 → X
  | 0, 0 => w.a • v 0 0
  | 0, 1 => w.r • v 1 0
  | 0, 2 => w.b₀ • v 0 2 + w.q₀ • v 1 1 + w.e • v 2 0
  | 1, 0 => w.r • v 0 1
  | 1, 1 => w.q₀ • v 0 2 + w.d • v 1 1 + w.q₂ • v 2 0
  | 1, 2 => w.r • v 2 1
  | 2, 0 => w.e • v 0 2 + w.q₂ • v 1 1 + w.b₂ • v 2 0
  | 2, 1 => w.r • v 1 2
  | 2, 2 => w.a • v 2 2

private def bond (w : IKWeights) : Two :=
  Matrix.of fun s x => w.act (fun i j => if s 0 = i ∧ s 1 = j then (1 : ℂ) else 0) (x 0) (x 1)

private def witness (w : IKWeights) : IKWeights :=
  ⟨2 * w.a * w.r ^ 2,
   2 * (w.b₀ * w.r ^ 2 + w.d * w.q₀ ^ 2),
   2 * (w.b₂ * w.r ^ 2 + w.d * w.q₂ ^ 2),
   2 * (w.a * w.q₀ ^ 2 + w.b₀ * w.q₂ ^ 2 + w.d * w.r ^ 2),
   w.r * (w.a ^ 2 + w.r ^ 2),
   w.a ^ 2 * w.q₀ + w.a * w.b₀ * w.q₀ - w.a * w.d * w.q₀ - w.a * w.e * w.q₂ +
     2 * w.b₀ * w.e * w.q₂ + w.q₀ * w.r ^ 2,
   w.a ^ 2 * w.q₂ + w.a * w.b₂ * w.q₂ - w.a * w.d * w.q₂ - w.a * w.e * w.q₀ +
     2 * w.b₂ * w.e * w.q₀ + w.q₂ * w.r ^ 2,
   2 * (w.d * w.q₀ * w.q₂ + w.e * w.r ^ 2)⟩

private def p1 (w : IKWeights) : ℂ := -2*w.a*w.e^2 - 2*w.a*w.q₀^2 + 2*w.a*w.r^2 + 2*w.b₀*w.e^2 - 2*w.b₀*w.r^2 - 2*w.d*w.q₀^2
private def p2 (w : IKWeights) : ℂ := w.a^2*w.e - w.a*w.b₀*w.e - w.a*w.b₂*w.e - w.a*w.q₀*w.q₂ + w.b₀*w.b₂*w.e - w.b₀*w.q₀*w.q₂ - 2*w.d*w.q₀*w.q₂ + w.e^3 + w.e*w.q₀^2 - 2*w.e*w.r^2
private def p3 (w : IKWeights) : ℂ := -2*w.a*w.q₀*w.r - w.b₀*w.q₀*w.r - w.d*w.q₀*w.r + 2*w.e*w.q₀*w.r - w.e*w.q₂*w.r
private def p4 (w : IKWeights) : ℂ := -2*w.a*w.e*w.q₀ - w.b₂*w.e*w.q₀ + w.d*w.e*w.q₀ + w.e^2*w.q₂ - w.q₀^2*w.q₂ + 2*w.q₀*w.r^2
private def p5 (w : IKWeights) : ℂ := -w.a^2*w.q₂ - w.a*w.b₂*w.q₂ + w.a*w.d*w.q₂ + 3*w.a*w.e*w.q₀ + w.b₀^2*w.q₂ + w.b₀*w.b₂*w.q₂ - w.b₀*w.d*w.q₂ - w.b₀*w.e*w.q₀ - 2*w.b₂*w.e*w.q₀ + w.e^2*w.q₂ + w.q₀^2*w.q₂ - 2*w.q₀*w.r^2
private def p6 (w : IKWeights) : ℂ := w.a^2*w.r - w.d^2*w.r - w.q₀^2*w.r + 2*w.q₀*w.q₂*w.r - w.q₂^2*w.r
private def p7 (w : IKWeights) : ℂ := w.b₀*w.q₀*w.q₂ - w.b₂*w.q₀*w.q₂ - w.e*w.q₀^2 + w.e*w.q₂^2
private def p8 (w : IKWeights) : ℂ := 2*w.a*w.e*w.q₂ + w.b₀*w.e*w.q₂ - w.d*w.e*w.q₂ - w.e^2*w.q₀ + w.q₀*w.q₂^2 - 2*w.q₂*w.r^2
private def p9 (w : IKWeights) : ℂ := -w.a^2*w.r + w.b₀^2*w.r + w.e^2*w.r - w.q₀^2*w.r
private def p10 (w : IKWeights) : ℂ := -w.b₀*w.e*w.r - w.b₂*w.e*w.r + w.q₀*w.q₂*w.r
private def p11 (w : IKWeights) : ℂ := -2*w.b₀*w.e^2 - 2*w.b₀*w.q₂^2 + 2*w.b₀*w.r^2 + 2*w.b₂*w.e^2 + 2*w.b₂*w.q₀^2 - 2*w.b₂*w.r^2 + 2*w.d*w.q₀^2 - 2*w.d*w.q₂^2
private def p12 (w : IKWeights) : ℂ := w.b₀*w.q₀*w.r - 2*w.b₀*w.q₂*w.r + 2*w.b₂*w.q₀*w.r - w.b₂*w.q₂*w.r + w.d*w.q₀*w.r - w.d*w.q₂*w.r - w.e*w.q₀*w.r + w.e*w.q₂*w.r
private def p13 (w : IKWeights) : ℂ := w.a^2*w.q₀ + w.a*w.b₀*w.q₀ - w.a*w.d*w.q₀ - 3*w.a*w.e*w.q₂ - w.b₀*w.b₂*w.q₀ + 2*w.b₀*w.e*w.q₂ - w.b₂^2*w.q₀ + w.b₂*w.d*w.q₀ + w.b₂*w.e*w.q₂ - w.e^2*w.q₀ - w.q₀*w.q₂^2 + 2*w.q₂*w.r^2
private def p14 (w : IKWeights) : ℂ := -w.a^2*w.e + w.a*w.b₀*w.e + w.a*w.b₂*w.e + w.a*w.q₀*w.q₂ - w.b₀*w.b₂*w.e + w.b₂*w.q₀*w.q₂ + 2*w.d*w.q₀*w.q₂ - w.e^3 - w.e*w.q₂^2 + 2*w.e*w.r^2
private def p15 (w : IKWeights) : ℂ := w.a^2*w.q₀ + w.a*w.b₀*w.q₀ - w.a*w.d*w.q₀ - w.a*w.e*w.q₂ + w.b₀*w.d*w.q₀ + 2*w.b₀*w.e*w.q₂ - 2*w.d^2*w.q₀ + w.d*w.e*w.q₂ - w.q₀^3 - w.q₀*w.q₂^2 + 2*w.q₀*w.r^2
private def p16 (w : IKWeights) : ℂ := 2*w.a*w.q₂*w.r + w.b₂*w.q₂*w.r + w.d*w.q₂*w.r + w.e*w.q₀*w.r - 2*w.e*w.q₂*w.r
private def p17 (w : IKWeights) : ℂ := 2*w.a*w.q₀^2 - 2*w.a*w.q₂^2 + 2*w.b₀*w.q₂^2 - 2*w.b₂*w.q₀^2
private def p18 (w : IKWeights) : ℂ := -w.a^2*w.q₂ - w.a*w.b₂*w.q₂ + w.a*w.d*w.q₂ + w.a*w.e*w.q₀ - w.b₂*w.d*w.q₂ - 2*w.b₂*w.e*w.q₀ + 2*w.d^2*w.q₂ - w.d*w.e*w.q₀ + w.q₀^2*w.q₂ + w.q₂^3 - 2*w.q₂*w.r^2
private def p19 (w : IKWeights) : ℂ := w.a^2*w.r - w.b₂^2*w.r - w.e^2*w.r + w.q₂^2*w.r
private def p20 (w : IKWeights) : ℂ := 2*w.a*w.e^2 + 2*w.a*w.q₂^2 - 2*w.a*w.r^2 - 2*w.b₂*w.e^2 + 2*w.b₂*w.r^2 + 2*w.d*w.q₂^2

private def Vanish (w : IKWeights) : Prop :=
  w.p1 = 0 ∧ w.p2 = 0 ∧ w.p3 = 0 ∧ w.p4 = 0 ∧ w.p5 = 0 ∧
  w.p6 = 0 ∧ w.p7 = 0 ∧ w.p8 = 0 ∧ w.p9 = 0 ∧ w.p10 = 0 ∧
  w.p11 = 0 ∧ w.p12 = 0 ∧ w.p13 = 0 ∧ w.p14 = 0 ∧ w.p15 = 0 ∧
  w.p16 = 0 ∧ w.p17 = 0 ∧ w.p18 = 0 ∧ w.p19 = 0 ∧ w.p20 = 0

private def residual (w : IKWeights) : Three :=
  ⁅leftBond w.bond + rightBond w.bond, ⁅leftBond w.bond, rightBond w.bond⁆⁆ -
    (rightBond w.witness.bond - leftBond w.witness.bond)

private def expansion (w : IKWeights) : Fin 3 → Fin 3 → Fin 3 → State
  | 0, 0, 2 => (w.p1 • ket 0 0 2) + (w.p2 • ket 0 2 0) + (w.p3 • ket 1 0 1) + (w.p4 • ket 1 1 0)
  | 0, 1, 1 => (w.p5 • ket 0 2 0) + (w.p6 • ket 1 0 1) + (w.p7 • ket 1 1 0) + (w.p8 • ket 2 0 0)
  | 0, 1, 2 => (w.p9 • ket 0 2 1) + -(w.p9 • ket 1 0 2) + (w.p10 • ket 1 2 0) + -(w.p10 • ket 2 0 1)
  | 0, 2, 0 => (w.p2 • ket 0 0 2) + (w.p5 • ket 0 1 1) + (w.p11 • ket 0 2 0) + (w.p12 • ket 1 0 1) + (w.p13 • ket 1 1 0) + (w.p14 • ket 2 0 0)
  | 0, 2, 1 => (w.p9 • ket 0 1 2) + (w.p15 • ket 1 1 1) + (w.p7 • ket 1 2 0) + -(w.p10 • ket 2 1 0)
  | 0, 2, 2 => -(w.p1 • ket 0 2 2) + -(w.p3 • ket 1 2 1) + -(w.p2 • ket 2 0 2) + -(w.p4 • ket 2 1 1)
  | 1, 0, 1 => (w.p3 • ket 0 0 2) + (w.p6 • ket 0 1 1) + (w.p12 • ket 0 2 0) + -(w.p6 • ket 1 1 0) + (w.p16 • ket 2 0 0)
  | 1, 0, 2 => -(w.p9 • ket 0 1 2) + -(w.p15 • ket 1 1 1) + -(w.p7 • ket 2 0 1) + (w.p10 • ket 2 1 0)
  | 1, 1, 0 => (w.p4 • ket 0 0 2) + (w.p7 • ket 0 1 1) + (w.p13 • ket 0 2 0) + -(w.p6 • ket 1 0 1) + (w.p17 • ket 1 1 0)
  | 1, 1, 1 => (w.p15 • ket 0 2 1) + -(w.p15 • ket 1 0 2) + (w.p18 • ket 1 2 0) + -(w.p18 • ket 2 0 1)
  | 1, 1, 2 => -(w.p6 • ket 1 2 1) + -(w.p5 • ket 2 0 2) + -(w.p7 • ket 2 1 1) + -(w.p8 • ket 2 2 0)
  | 1, 2, 0 => (w.p10 • ket 0 1 2) + (w.p7 • ket 0 2 1) + (w.p18 • ket 1 1 1) + (w.p19 • ket 2 1 0)
  | 1, 2, 1 => -(w.p3 • ket 0 2 2) + -(w.p6 • ket 1 1 2) + -(w.p12 • ket 2 0 2) + (w.p6 • ket 2 1 1) + -(w.p16 • ket 2 2 0)
  | 2, 0, 0 => (w.p8 • ket 0 1 1) + (w.p14 • ket 0 2 0) + (w.p16 • ket 1 0 1) + (w.p20 • ket 2 0 0)
  | 2, 0, 1 => -(w.p10 • ket 0 1 2) + -(w.p7 • ket 1 0 2) + -(w.p18 • ket 1 1 1) + -(w.p19 • ket 2 1 0)
  | 2, 0, 2 => -(w.p2 • ket 0 2 2) + -(w.p5 • ket 1 1 2) + -(w.p12 • ket 1 2 1) + -(w.p11 • ket 2 0 2) + -(w.p13 • ket 2 1 1) + -(w.p14 • ket 2 2 0)
  | 2, 1, 0 => -(w.p10 • ket 0 2 1) + (w.p10 • ket 1 0 2) + (w.p19 • ket 1 2 0) + -(w.p19 • ket 2 0 1)
  | 2, 1, 1 => -(w.p4 • ket 0 2 2) + -(w.p7 • ket 1 1 2) + (w.p6 • ket 1 2 1) + -(w.p13 • ket 2 0 2) + -(w.p17 • ket 2 1 1)
  | 2, 2, 0 => -(w.p8 • ket 1 1 2) + -(w.p16 • ket 1 2 1) + -(w.p14 • ket 2 0 2) + -(w.p20 • ket 2 2 0)
  | _, _, _ => 0

private theorem left_act (w : IKWeights) (i j k : Fin 3) :
    leftBond w.bond *ᵥ ket i j k = w.act (fun a b => ket a b k) i j := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, leftBond_apply]
  fin_cases i <;> fin_cases j <;> by_cases h : s 2 = k <;>
    simp [bond, act, ket_apply, h]

private theorem right_act (w : IKWeights) (i j k : Fin 3) :
    rightBond w.bond *ᵥ ket i j k = w.act (ket i) j k := by
  funext s
  rw [ket, Matrix.mulVec_single_one, Matrix.col_apply, rightBond_apply]
  fin_cases j <;> fin_cases k <;> by_cases h : s 0 = i <;>
    simp [bond, act, ket_apply, h]

set_option maxHeartbeats 800000 in
-- Expand 27 sparse three-site columns of the abstract eight-weight residual.
private theorem columns (w : IKWeights) (i j k : Fin 3) :
    w.residual *ᵥ ket i j k = w.expansion i j k := by
  revert i j k
  apply all_three <;> apply all_three <;> apply all_three <;>
    simp only [residual, Ring.lie_def, Matrix.add_mulVec, Matrix.sub_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul,
      left_act, right_act, act, expansion, witness,
      p1, p2, p3, p4, p5, p6, p7, p8, p9, p10,
      p11, p12, p13, p14, p15, p16, p17, p18, p19, p20] <;>
    module

private theorem identity_of_vanish (w : IKWeights) (h : w.Vanish) :
    LocalIdentity w.bond w.witness.bond := by
  suffices w.residual = 0 from sub_eq_zero.mp this
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
          h11, h12, h13, h14, h15, h16, h17, h18, h19, h20⟩ := h
  apply Matrix.ext_of_mulVec_single
  intro s
  have hs : ![s 0, s 1, s 2] = s := by funext i; fin_cases i <;> rfl
  have hz (i j k : Fin 3) : w.expansion i j k = 0 := by
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [expansion, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
            h11, h12, h13, h14, h15, h16, h17, h18, h19, h20]
  simpa only [ket, hs, hz, Matrix.zero_mulVec] using w.columns (s 0) (s 1) (s 2)

end IKWeights

private def ikWeights (u : ℂ) : IKWeights :=
  ⟨(u ^ 4 + 1) * (u ^ 4 - u ^ 2 + 1),
   (u ^ 2 - 1) * (u ^ 6 + 2 * u ^ 2 + 1),
   -(u ^ 2 - 1) * (u ^ 6 + 2 * u ^ 4 + 1),
   -(u ^ 4 + 1) * (u ^ 4 - 3 * u ^ 2 + 1),
   2 * u ^ 2 * (u ^ 4 - u ^ 2 + 1),
   -2 * u * (u ^ 2 - 1),
   2 * u ^ 5 * (u ^ 2 - 1),
   2 * u ^ 4⟩

private theorem ikWeights_vanish (u : ℂ) : (ikWeights u).Vanish := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [ikWeights,
      IKWeights.p1, IKWeights.p2, IKWeights.p3, IKWeights.p4, IKWeights.p5,
      IKWeights.p6, IKWeights.p7, IKWeights.p8, IKWeights.p9, IKWeights.p10,
      IKWeights.p11, IKWeights.p12, IKWeights.p13, IKWeights.p14, IKWeights.p15,
      IKWeights.p16, IKWeights.p17, IKWeights.p18, IKWeights.p19, IKWeights.p20] <;>
    ring

-- Reduce the 81 entries of the gauged Izergin-Korepin bond into IKWeights at u = exp η
-- by proving the 10 distinct blockEntries identities once.
private theorem ik_gauged_eq {p : Parameters} {tR η : ℝ}
    (hk : p.K = orientedBlocks (tR * (Real.cosh (3 * η) + Real.sinh (2 * η) ^ 2) / 2)
      (tR * (Real.cosh (3 * η) - Real.sinh (2 * η) ^ 2) / 2)
      (tR * Real.sinh (4 * η) / 4)
      (tR * (Real.cosh (5 * η) + Real.cosh (3 * η)) / 4)
      (tR * Real.cosh η / 2)
      (tR * Real.sinh (2 * η) * (Real.cosh (3 * η) + Real.cosh η) / 6)
      (tR * (4 * Real.cosh η + 3 * Real.cosh (3 * η) - Real.cosh (5 * η)) / 36))
    (hv : p.v = diagonalField 0 (tR *
      (2 * Real.cosh (5 * η) + Real.cosh η - 3 * Real.cosh (3 * η)) / 9)) :
    let u : ℂ := (Real.exp η : ℂ)
    let g_val : ℝ := tR * Real.sinh (2 * η) * (Real.cosh (3 * η) + Real.cosh η) / 3
    gauged p g_val =
      ((tR : ℂ) * (u ^ 2 + 1) / (4 * u ^ 5)) • (ikWeights u).bond +
      (-((tR : ℂ) * (u ^ 2 + 1) * (u ^ 8 - u ^ 6 + 6 * u ^ 4 - u ^ 2 + 1)) / (36 * u ^ 5)) •
        (1 : Two) := by
  intro u g_val
  have hu : u ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.exp_pos η).ne'
  have he : Complex.exp (η : ℂ) = u := by simp [u, Complex.ofReal_exp]
  have hne (n : ℕ) : Complex.exp ((n : ℂ) * (η : ℂ)) = u ^ n := by
    rw [Complex.exp_nat_mul, he]
  have hneg (n : ℕ) : Complex.exp (-((n : ℂ) * (η : ℂ))) = (u ^ n)⁻¹ := by
    rw [Complex.exp_neg, hne]
  have hc1 : (Real.cosh η : ℂ) = (u + u⁻¹) / 2 := by
    rw [Complex.ofReal_cosh, Complex.cosh, Complex.exp_neg, he]
  have hc3 : (Real.cosh (3 * η) : ℂ) = (u ^ 3 + (u ^ 3)⁻¹) / 2 := by
    rw [Complex.ofReal_cosh]; push_cast; rw [Complex.cosh]; congr 1
    simpa using congrArg₂ (· + ·) (hne 3) (hneg 3)
  have hc5 : (Real.cosh (5 * η) : ℂ) = (u ^ 5 + (u ^ 5)⁻¹) / 2 := by
    rw [Complex.ofReal_cosh]; push_cast; rw [Complex.cosh]; congr 1
    simpa using congrArg₂ (· + ·) (hne 5) (hneg 5)
  have hs2 : (Real.sinh (2 * η) : ℂ) = (u ^ 2 - (u ^ 2)⁻¹) / 2 := by
    rw [Complex.ofReal_sinh]; push_cast; rw [Complex.sinh]; congr 1
    simpa using congrArg₂ (· - ·) (hne 2) (hneg 2)
  have hs4 : (Real.sinh (4 * η) : ℂ) = (u ^ 4 - (u ^ 4)⁻¹) / 2 := by
    rw [Complex.ofReal_sinh]; push_cast; rw [Complex.sinh]; congr 1
    simpa using congrArg₂ (· - ·) (hne 4) (hneg 4)
  set A : ℂ := ((tR * (Real.cosh (3 * η) + Real.sinh (2 * η) ^ 2) / 2 : ℝ) : ℂ)
  set B : ℂ := ((tR * (Real.cosh (3 * η) - Real.sinh (2 * η) ^ 2) / 2 : ℝ) : ℂ)
  set C : ℂ := ((tR * Real.sinh (4 * η) / 4 : ℝ) : ℂ)
  set D : ℂ := ((tR * (Real.cosh (5 * η) + Real.cosh (3 * η)) / 4 : ℝ) : ℂ)
  set E : ℂ := ((tR * Real.cosh η / 2 : ℝ) : ℂ)
  set F : ℂ := ((tR * Real.sinh (2 * η) * (Real.cosh (3 * η) + Real.cosh η) / 6 : ℝ) : ℂ)
  set L : ℂ := ((tR * (4 * Real.cosh η + 3 * Real.cosh (3 * η) - Real.cosh (5 * η)) / 36 : ℝ) : ℂ)
  set H : ℂ := ((tR * (2 * Real.cosh (5 * η) + Real.cosh η - 3 * Real.cosh (3 * η)) / 9 : ℝ) : ℂ)
  set G : ℂ := (g_val : ℂ)
  set α : ℂ := (tR : ℂ) * (u ^ 2 + 1) / (4 * u ^ 5)
  set sh : ℂ := -((tR : ℂ) * (u ^ 2 + 1) * (u ^ 8 - u ^ 6 + 6 * u ^ 4 - u ^ 2 + 1)) / (36 * u ^ 5)
  have hA : A = (tR : ℂ) * ((u ^ 3 + (u ^ 3)⁻¹) / 2 + ((u ^ 2 - (u ^ 2)⁻¹) / 2) ^ 2) / 2 := by
    simp only [A, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_pow,
      Complex.ofReal_ofNat, hc3, hs2]
  have hB : B = (tR : ℂ) * ((u ^ 3 + (u ^ 3)⁻¹) / 2 - ((u ^ 2 - (u ^ 2)⁻¹) / 2) ^ 2) / 2 := by
    simp only [B, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_pow,
      Complex.ofReal_ofNat, hc3, hs2]
  have hC : C = (tR : ℂ) * ((u ^ 4 - (u ^ 4)⁻¹) / 2) / 4 := by
    simp only [C, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hs4]
  have hD : D = (tR : ℂ) * ((u ^ 5 + (u ^ 5)⁻¹) / 2 + (u ^ 3 + (u ^ 3)⁻¹) / 2) / 4 := by
    simp only [D, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, hc5, hc3]
  have hE : E = (tR : ℂ) * ((u + u⁻¹) / 2) / 2 := by
    simp only [E, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, hc1]
  have hF : F = (tR : ℂ) * ((u ^ 2 - (u ^ 2)⁻¹) / 2) *
      ((u ^ 3 + (u ^ 3)⁻¹) / 2 + (u + u⁻¹) / 2) / 6 := by
    simp only [F, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, hs2, hc3, hc1]
  have hL : L = (tR : ℂ) * (4 * ((u + u⁻¹) / 2) + 3 * ((u ^ 3 + (u ^ 3)⁻¹) / 2) -
      (u ^ 5 + (u ^ 5)⁻¹) / 2) / 36 := by
    simp only [L, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_ofNat, hc1, hc3, hc5]
  have hH : H = (tR : ℂ) * (2 * ((u ^ 5 + (u ^ 5)⁻¹) / 2) + (u + u⁻¹) / 2 -
      3 * ((u ^ 3 + (u ^ 3)⁻¹) / 2)) / 9 := by
    simp only [H, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_sub,
      Complex.ofReal_ofNat, hc5, hc1, hc3]
  have hG : G = (tR : ℂ) * ((u ^ 2 - (u ^ 2)⁻¹) / 2) *
      ((u ^ 3 + (u ^ 3)⁻¹) / 2 + (u + u⁻¹) / 2) / 3 := by
    simp only [G, g_val, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_add,
      Complex.ofReal_ofNat, hs2, hc3, hc1]
  have e00 : D + H + L = α * (ikWeights u).a + sh := by
    simp only [hD, hH, hL, α, sh, ikWeights]; field_simp [hu]; ring
  have e01 : -(2 * F) + G - H / 2 - 2 * L = sh := by
    simp only [hF, hG, hH, hL, sh]; field_simp [hu]; ring
  have e10 : 2 * F - G - H / 2 - 2 * L = sh := by
    simp only [hF, hG, hH, hL, sh]; field_simp [hu]; ring
  have e01_10 : A + B = α * (ikWeights u).r := by
    simp only [hA, hB, α, ikWeights]; field_simp [hu]; ring
  have e02 : -D + 2 * F + 2 * G + H + L = α * (ikWeights u).b₀ + sh := by
    simp only [hD, hF, hG, hH, hL, α, sh, ikWeights]; field_simp [hu]; ring
  have e20 : -D - 2 * F - 2 * G + H + L = α * (ikWeights u).b₂ + sh := by
    simp only [hD, hF, hG, hH, hL, α, sh, ikWeights]; field_simp [hu]; ring
  have e11 : -(2 * H) + 4 * L = α * (ikWeights u).d + sh := by
    simp only [hH, hL, α, sh, ikWeights]; field_simp [hu]; ring
  have e02_11 : A - B - 2 * C = α * (ikWeights u).q₀ := by
    simp only [hA, hB, hC, α, ikWeights]; field_simp [hu]; ring
  have e11_20 : A - B + 2 * C = α * (ikWeights u).q₂ := by
    simp only [hA, hB, hC, α, ikWeights]; field_simp [hu]; ring
  have e02_20 : 2 * E = α * (ikWeights u).e := by
    simp only [hE, α, ikWeights]; field_simp [hu]; ring
  ext x y
  rw [gauged_entries hk hv]
  change blockEntries A B C D E F L H G (x 0) (x 1) (y 0) (y 1) =
    (α • (ikWeights u).bond + sh • (1 : Two)) x y
  simp only [IKWeights.bond, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, Matrix.one_apply,
    smul_eq_mul, pair_eq_iff]
  generalize x 0 = i, x 1 = j, y 0 = k, y 1 = m
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases m <;>
    simp [blockEntries, IKWeights.act, e00, e01, e10, e01_10, e02, e20, e11, e02_11, e11_20, e02_20]

public theorem periodicIzerginKorepin :
    Tasks.SpinOneNearestNeighbor.ReshetikhinCondition.periodic.izerginKorepin where
  nonempty := by
    refine ⟨⟨orientedBlocks
      ((1 / Real.cosh (3 * 1)) * (Real.cosh (3 * 1) + Real.sinh (2 * 1) ^ 2) / 2)
      ((1 / Real.cosh (3 * 1)) * (Real.cosh (3 * 1) - Real.sinh (2 * 1) ^ 2) / 2)
      ((1 / Real.cosh (3 * 1)) * Real.sinh (4 * 1) / 4)
      ((1 / Real.cosh (3 * 1)) * (Real.cosh (5 * 1) + Real.cosh (3 * 1)) / 4)
      ((1 / Real.cosh (3 * 1)) * Real.cosh 1 / 2)
      ((1 / Real.cosh (3 * 1)) * Real.sinh (2 * 1) * (Real.cosh (3 * 1) + Real.cosh 1) / 6)
      ((1 / Real.cosh (3 * 1)) * (4 * Real.cosh 1 + 3 * Real.cosh (3 * 1) - Real.cosh (5 * 1)) / 36),
      diagonalField 0 ((1 / Real.cosh (3 * 1)) *
        (2 * Real.cosh (5 * 1) + Real.cosh 1 - 3 * Real.cosh (3 * 1)) / 9)⟩,
      1, 1, by norm_num, rfl, rfl⟩
  applicable p _ := split_applicable p
  satisfies p hp := by
    obtain ⟨l, η, _, hk, hv⟩ := hp
    let tR : ℝ := l / Real.cosh (3 * η)
    let g_val : ℝ := tR * Real.sinh (2 * η) * (Real.cosh (3 * η) + Real.cosh η) / 3
    let u : ℂ := (Real.exp η : ℂ)
    refine ⟨gauged p g_val, gauged_isBondDensity p g_val,
      ((tR : ℂ) * (u ^ 2 + 1) / (4 * u ^ 5)) ^ 3 • (ikWeights u).witness.bond, ?_⟩
    rw [ik_gauged_eq (tR := tR) hk hv]
    exact lift_identity ((ikWeights u).identity_of_vanish (ikWeights_vanish u)) _ _

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition
