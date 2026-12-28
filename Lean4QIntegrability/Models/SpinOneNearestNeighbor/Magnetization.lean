module

public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Conditions
public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Rotation
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Selection rules for a single spin and a directed bond

In the magnetic basis, level `i` has magnetization `1 - i`. We label a site by
`i` and a bond by `i + k`. Equality of labels is equivalent to equality of
magnetizations, also after reduction modulo a positive integer.

The eight generators are linearly independent over the complex numbers.
This lets us recover coefficient invariance from the selection rules, first
for the potential and then for each leg of the bond.
-/

@[expose] public section

namespace Lean4QIntegrability.SpinOneNearestNeighbor

open Complex (I)

noncomputable section

/-- The adjacent-level matrix element of X. -/
def spinAmplitude : ℂ := (Real.sqrt 2 : ℂ) / 2

theorem spinAmplitude_inv : (Real.sqrt 2 : ℂ)⁻¹ = spinAmplitude := by
  have h : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  apply inv_eq_of_mul_eq_one_right
  unfold spinAmplitude
  linear_combination h / 2

/-- The catalog generators expressed in terms of the three spin components. -/
theorem spinBasis : generator = ![Spin.sx 2, Spin.sy 2, Spin.sz 2,
    Spin.sx 2 ^ 2 - Spin.sy 2 ^ 2, (3 : ℂ) • (Spin.sz 2 ^ 2) - (2 : ℂ) • (1 : Spin.Mat 2),
    Spin.sx 2 * Spin.sy 2 + Spin.sy 2 * Spin.sx 2,
    Spin.sy 2 * Spin.sz 2 + Spin.sz 2 * Spin.sy 2,
    Spin.sz 2 * Spin.sx 2 + Spin.sx 2 * Spin.sz 2] := by
  rw [← quadrupole_xx_yy, ← quadrupole_zz, ← quadrupole_xy]
  rfl

theorem spinX_entries : Spin.sx 2 =
    !![0, spinAmplitude, 0; spinAmplitude, 0, spinAmplitude; 0, spinAmplitude, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Spin.sx, Spin.lowering_apply, Spin.raising, Spin.Level, spinAmplitude] <;> ring

theorem spinY_entries : Spin.sy 2 =
    !![0, -I * spinAmplitude, 0; I * spinAmplitude, 0, -I * spinAmplitude; 0, I * spinAmplitude, 0] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    norm_num [Spin.sy, Spin.lowering_apply, Spin.raising, Spin.Level, spinAmplitude] <;> ring

theorem spinZ_entries : Spin.sz 2 = !![1, 0, 0; 0, 0, 0; 0, 0, -1] := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [Spin.sz, Spin.Level, Matrix.diagonal_apply]

/-- Coefficients may be complex when one leg of a bond has already been evaluated. -/
def spinEntry (v : Fin 8 → ℂ) (i j : Fin 3) : ℂ :=
  ∑ a, v a * generator a i j

set_option maxHeartbeats 800000 in
-- The nine entries each expand eight generators and the products defining the quadrupoles.
theorem spinEntry_table (v : Fin 8 → ℂ) (i j : Fin 3) :
    spinEntry v i j =
      !![v 2 + v 4, spinAmplitude * (v 0 + v 7 - I * (v 1 + v 6)), v 3 - I * v 5;
        spinAmplitude * (v 0 + v 7 + I * (v 1 + v 6)), -2 * v 4,
          spinAmplitude * (v 0 - v 7 - I * (v 1 - v 6));
        v 3 + I * v 5, spinAmplitude * (v 0 - v 7 + I * (v 1 - v 6)), v 4 - v 2] i j := by
  fin_cases i <;> fin_cases j <;>
    norm_num [spinEntry, generator, spinX_entries, spinY_entries, spinZ_entries, Spin.Level,
      Matrix.mul_apply, Fin.sum_univ_succ] <;> ring

private theorem spinEntry_zero {v : Fin 8 → ℂ} (h : ∀ i j, spinEntry v i j = 0) : v = 0 := by
  have ns : spinAmplitude ≠ 0 := by norm_num [spinAmplitude]
  have f (i j : Fin 3) := h i j
  have a := f 0 1
  have b := f 1 0
  have c := f 1 2
  have d := f 2 1
  have e := f 0 2
  have g := f 2 0
  have k := f 0 0
  have l := f 1 1
  norm_num [spinEntry_table, ns] at a b c d e g k l
  funext i
  rw [Pi.zero_apply]
  fin_cases i
  · change v 0 = 0
    linear_combination (a + b + c + d) / 4
  · apply (mul_eq_zero.mp (show I * v 1 = 0 from ?_)).resolve_left Complex.I_ne_zero
    linear_combination (b - a + d - c) / 4
  · change v 2 = 0
    linear_combination k - l
  · change v 3 = 0
    linear_combination (e + g) / 2
  · exact l
  · apply (mul_eq_zero.mp (show I * v 5 = 0 from ?_)).resolve_left Complex.I_ne_zero
    linear_combination (g - e) / 2
  · apply (mul_eq_zero.mp (show I * v 6 = 0 from ?_)).resolve_left Complex.I_ne_zero
    linear_combination (b - a - d + c) / 4
  · change v 7 = 0
    linear_combination (a + b - c - d) / 4

theorem spinEntry_injective {v w : Fin 8 → ℂ} (h : ∀ i j, spinEntry v i j = spinEntry w i j) :
    v = w := by
  apply sub_eq_zero.mp
  apply spinEntry_zero
  intro i j
  simpa only [spinEntry, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib] using sub_eq_zero.mpr (h i j)

/-- Phase of a transition with one unit of magnetization. -/
def phase (t : ℝ) : ℂ := Complex.exp (t * I)

private theorem phase_sq (t : ℝ) : phase (2 * t) = phase t ^ 2 := by
  simp only [phase, two_mul, Complex.ofReal_add, add_mul, Complex.exp_add, pow_two]

private theorem phase_plus (t : ℝ) (x y : ℂ) :
    Real.cos t * x - Real.sin t * y + I * (Real.sin t * x + Real.cos t * y) =
      phase t * (x + I * y) := by
  rw [phase, Complex.exp_ofReal_mul_I]
  linear_combination - (Real.sin t : ℂ) * y * Complex.I_sq

private theorem phase_minus (t : ℝ) (x y : ℂ) :
    phase t * (Real.cos t * x - Real.sin t * y - I * (Real.sin t * x + Real.cos t * y)) =
      x - I * y := by
  have eq := phase_plus (-t) x (-y)
  rw [Real.cos_neg, Real.sin_neg, Complex.ofReal_neg] at eq
  calc
    _ = phase t * (phase (-t) * (x + I * -y)) := by rw [← eq]; ring
    _ = _ := by
      rw [← mul_assoc, phase, phase, ← Complex.exp_add, Complex.ofReal_neg, neg_mul,
        add_neg_cancel, Complex.exp_zero]
      ring

def siteCoeff (v : Fin 8 → ℝ) (i j : Fin 3) : ℂ := spinEntry (fun a => v a) i j

/-- Matrix element from the input levels `(j,l)` to the output levels `(i,k)`. -/
def bondCoeff (K : Matrix (Fin 8) (Fin 8) ℝ) (i k j l : Fin 3) : ℂ :=
  ∑ a, ∑ b, (K a b : ℂ) * generator a i j * generator b k l

theorem siteCoeff_injective {v w : Fin 8 → ℝ}
    (h : ∀ i j, siteCoeff v i j = siteCoeff w i j) : v = w := by
  have hv := spinEntry_injective (v := fun a => v a) (w := fun a => w a) h
  exact funext fun a => Complex.ofReal_injective (congrFun hv a)

theorem bondCoeff_columns (K : Matrix (Fin 8) (Fin 8) ℝ) (i k j l : Fin 3) :
    bondCoeff K i k j l = spinEntry (fun b => siteCoeff (fun a => K a b) i j) k l := by
  unfold bondCoeff spinEntry siteCoeff
  rw [Finset.sum_comm]
  simp only [spinEntry, Finset.sum_mul]

theorem bondCoeff_rows (K : Matrix (Fin 8) (Fin 8) ℝ) (i k j l : Fin 3) :
    bondCoeff K i k j l = spinEntry (fun a => siteCoeff (K a) k l) i j := by
  unfold bondCoeff spinEntry siteCoeff
  simp only [spinEntry, Finset.sum_mul, mul_right_comm]

theorem bondCoeff_injective {K L : Matrix (Fin 8) (Fin 8) ℝ}
    (h : ∀ i k j l, bondCoeff K i k j l = bondCoeff L i k j l) : K = L := by
  simp only [bondCoeff_rows] at h
  apply Matrix.ext
  intro a b
  suffices K a = L a from congrFun this b
  apply siteCoeff_injective
  intro k l
  exact congrFun (spinEntry_injective (fun i j => h i k j l)) a

set_option maxHeartbeats 800000 in
-- Computing all entries involves both angular speeds and their complex phases.
theorem zRotation_siteCoeff (t : ℝ) (v : Fin 8 → ℝ) (i j : Fin 3) :
    phase t ^ j.val * siteCoeff ((zRotation t).mulVec v) i j =
    phase t ^ i.val * siteCoeff v i j := by
  rw [zRotation_mulVec]
  have up := phase_plus (2 * t) (v 3) (v 5)
  have dn := phase_minus (2 * t) (v 3) (v 5)
  rw [phase_sq] at up dn
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, -Complex.ofReal_cos, -Complex.ofReal_sin]
  · linear_combination spinAmplitude * phase_minus t (v 0 + (v 7 : ℂ)) (v 1 + (v 6 : ℂ))
  · exact dn
  · linear_combination spinAmplitude * phase_plus t (v 0 + (v 7 : ℂ)) (v 1 + (v 6 : ℂ))
  · linear_combination spinAmplitude * phase t * phase_minus t (v 0 - (v 7 : ℂ)) (v 1 - (v 6 : ℂ))
  · exact up
  · linear_combination spinAmplitude * phase t * phase_plus t (v 0 - (v 7 : ℂ)) (v 1 - (v 6 : ℂ))

private theorem spinEntry_smul (z : ℂ) (v : Fin 8 → ℂ) (i j : Fin 3) :
    z * spinEntry v i j = spinEntry (fun a => z * v a) i j := by
  simp only [spinEntry, Finset.mul_sum, mul_assoc]

/-- Rotation of the two legs adds their phase exponents. -/
theorem zRotation_bondCoeff (t : ℝ) (K : Matrix (Fin 8) (Fin 8) ℝ) (i k j l : Fin 3) :
    phase t ^ (j.val + l.val) * bondCoeff (zRotation t * K * (zRotation t).transpose) i k j l =
    phase t ^ (i.val + k.val) * bondCoeff K i k j l := by
  let R := zRotation t
  have right : phase t ^ l.val * bondCoeff (R * K * R.transpose) i k j l =
      phase t ^ k.val * bondCoeff (R * K) i k j l := by
    rw [bondCoeff_rows, bondCoeff_rows, spinEntry_smul, spinEntry_smul]
    congr 1
    funext a
    have row : (R * K * R.transpose) a = R.mulVec ((R * K) a) := by
      funext b
      simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm]
    rw [row]
    exact zRotation_siteCoeff t ((R * K) a) k l
  have left : phase t ^ j.val * bondCoeff (R * K) i k j l =
      phase t ^ i.val * bondCoeff K i k j l := by
    rw [bondCoeff_columns, bondCoeff_columns, spinEntry_smul, spinEntry_smul]
    congr 1
    funext b
    exact zRotation_siteCoeff t (fun a => K a b) i j
  rw [pow_add, pow_add, mul_assoc, right, mul_left_comm, left, mul_left_comm, mul_assoc]

/-- A potential and a bond are block diagonal for the specified charge labels. -/
def preservesCharge {α : Type*} (q : ℕ → α) (p : Parameters) : Prop :=
  (∀ i j : Fin 3, q i.val ≠ q j.val → siteCoeff p.v i j = 0) ∧
  (∀ i k j l : Fin 3, q (i.val + k.val) ≠ q (j.val + l.val) → bondCoeff p.K i k j l = 0)

private theorem phase_eq_iff {a b x y : ℂ} (hb : b ≠ 0) (h : b * x = a * y) :
    x = y ↔ (a ≠ b → y = 0) := by
  constructor
  · rintro rfl ne
    exact (mul_eq_mul_right_iff.mp h).resolve_left (Ne.symm ne)
  · intro e
    apply mul_left_cancel₀ hb
    rw [h]
    by_cases h' : a = b
    · rw [h']
    · rw [e h', mul_zero, mul_zero]

theorem rotationFixes_iff_phase (p : Parameters) (t : ℝ) :
    rotationFixes p t ↔ preservesCharge (fun n : ℕ => phase t ^ n) p := by
  have nz (n : ℕ) : phase t ^ n ≠ 0 := pow_ne_zero _ (Complex.exp_ne_zero _)
  unfold rotationFixes fixesCoefficients preservesCharge
  constructor
  · rintro ⟨hK, hv⟩
    exact ⟨fun i j => (phase_eq_iff (nz _) (zRotation_siteCoeff t p.v i j)).mp (by rw [hv]),
      fun i k j l => (phase_eq_iff (nz _) (zRotation_bondCoeff t p.K i k j l)).mp (by rw [hK])⟩
  · rintro ⟨hv, hK⟩
    exact ⟨bondCoeff_injective fun i k j l =>
      (phase_eq_iff (nz _) (zRotation_bondCoeff t p.K i k j l)).mpr (hK i k j l),
      siteCoeff_injective fun i j =>
        (phase_eq_iff (nz _) (zRotation_siteCoeff t p.v i j)).mpr (hv i j)⟩

/-- A rotation by a primitive `n`th root of unity detects charge modulo `n`. -/
theorem rotationFixes_iff_mod (p : Parameters) (n : ℕ) (hn : n ≠ 0) :
    rotationFixes p (2 * Real.pi / n) ↔ preservesCharge (fun j => j % n) p := by
  have z : IsPrimitiveRoot (phase (2 * Real.pi / n)) n := by
    rw [phase, Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat,
      Complex.ofReal_natCast, div_mul_eq_mul_div]
    exact Complex.isPrimitiveRoot_exp n hn
  have h (a b : ℕ) : phase (2 * Real.pi / n) ^ a = phase (2 * Real.pi / n) ^ b ↔
      a % n = b % n := by
    have hfin : IsOfFinOrder (phase (2 * Real.pi / n)) :=
      isOfFinOrder_iff_pow_eq_one.mpr ⟨n, Nat.pos_of_ne_zero hn, z.pow_eq_one⟩
    rw [hfin.pow_inj_mod, ← z.eq_orderOf]
  rw [rotationFixes_iff_phase]
  simp only [preservesCharge, ne_eq, h]

/-- The labels range from zero to four, so a fifth root distinguishes all of them. -/
theorem u1_iff_charge (p : Parameters) : u1 p ↔ preservesCharge id p := by
  constructor
  · intro h
    have f := (rotationFixes_iff_mod p 5 (by decide)).mp (h _)
    refine ⟨fun i j hij => f.1 i j ?_, fun i k j l hij => f.2 i k j l ?_⟩ <;>
      simp only [id_eq] at * <;> omega
  · intro h t
    apply (rotationFixes_iff_phase p t).mpr
    exact ⟨fun i j ne => h.1 i j (fun e => ne (congrArg (fun m : ℕ => phase t ^ m) e)),
      fun i k j l ne => h.2 i k j l (fun e => ne (congrArg (fun m : ℕ => phase t ^ m) e))⟩

theorem potential_eq_siteCoeff (p : Parameters) (i j : Fin 3) :
    potential p i j = siteCoeff p.v i j := by
  simp only [siteCoeff, spinEntry, potential, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

def bondMatrix (p : Parameters) : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun x y => bondCoeff p.K x.1 x.2 y.1 y.2

/-- Total magnetization on the two sites of a directed bond. -/
def pairZ : Matrix (Fin 3 × Fin 3) (Fin 3 × Fin 3) ℂ :=
  Matrix.of fun x y => Spin.sz 2 x.1 y.1 * (1 : Spin.Mat 2) x.2 y.2 +
    (1 : Spin.Mat 2) x.1 y.1 * Spin.sz 2 x.2 y.2

theorem pairZ_diagonal : pairZ = Matrix.diagonal fun x => (2 : ℂ) - (x.1.val + x.2.val : ℕ) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  by_cases h : a = c <;> by_cases g : b = d <;>
    simp [pairZ, Spin.sz, Spin.Level, Matrix.diagonal_apply, Matrix.one_apply, h, g]
  ring

theorem diagonal_charge {ι : Type} [Fintype ι] [DecidableEq ι]
    (m : ℂ) (q : ι → ℕ) (A : Matrix ι ι ℂ) :
    Commute (Matrix.diagonal fun i => m - (q i : ℂ)) A ↔
      ∀ i j, q i ≠ q j → A i j = 0 := by
  change _ * A = A * _ ↔ _
  rw [← Matrix.ext_iff]
  simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
  constructor
  · intro h i j ne
    have e := h i j
    rw [mul_comm (A i j), mul_eq_mul_right_iff] at e
    exact e.resolve_left (fun h' => ne (by simpa using h'))
  · intro h i j
    by_cases e : q i = q j
    · rw [e, mul_comm]
    · rw [h i j e, zero_mul, mul_zero]

theorem u1_iff_commute (p : Parameters) :
    u1 p ↔ Commute (Spin.sz 2) (potential p) ∧ Commute pairZ (bondMatrix p) := by
  have hz : Spin.sz 2 = Matrix.diagonal (fun i : Fin 3 => (1 : ℂ) - i.val) := by
    norm_num [Spin.sz, Spin.Level]
  rw [u1_iff_charge, hz, pairZ_diagonal, diagonal_charge 1 Fin.val, diagonal_charge 2
    (fun x : Fin 3 × Fin 3 => x.1.val + x.2.val)]
  simp only [preservesCharge, id_eq, potential_eq_siteCoeff, Prod.forall, bondMatrix, Matrix.of_apply]

theorem spinZ_injective (i j : Fin 3) :
    Spin.sz 2 i i = Spin.sz 2 j j ↔ i.val = j.val := by
  simp [Spin.sz]

theorem pairZ_injective (i k j l : Fin 3) :
    Spin.sz 2 i i + Spin.sz 2 k k = Spin.sz 2 j j + Spin.sz 2 l l ↔
      i.val + k.val = j.val + l.val := by
  have z (a b : Fin 3) :
      Spin.sz 2 a a + Spin.sz 2 b b = (2 : ℂ) - (a.val + b.val : ℕ) := by
    simp [Spin.sz]
    ring
  rw [z, z, sub_right_inj, Nat.cast_inj]

theorem spinParity (i j : Fin 3) :
    (![-1, 1, -1] : Fin 3 → ℂ) i = ![-1, 1, -1] j ↔ i.val % 2 = j.val % 2 := by
  fin_cases i <;> fin_cases j <;> norm_num

theorem pairParity (i k j l : Fin 3) :
    (![-1, 1, -1] : Fin 3 → ℂ) i * ![-1, 1, -1] k = ![-1, 1, -1] j * ![-1, 1, -1] l ↔
      (i.val + k.val) % 2 = (j.val + l.val) % 2 := by
  fin_cases i <;> fin_cases k <;> fin_cases j <;> fin_cases l <;> norm_num

theorem pi_iff_charge (p : Parameters) :
    rotationFixes p Real.pi ↔ preservesCharge (fun j => j % 2) p := by
  simpa using rotationFixes_iff_mod p 2 (by decide)

theorem third_iff_charge (p : Parameters) :
    rotationFixes p (2 * Real.pi / 3) ↔ preservesCharge (fun j => j % 3) p := by
  simpa using rotationFixes_iff_mod p 3 (by decide)

/-- A third turn already separates all one-site levels. Only a bond can break U(1). -/
theorem third_not_all_iff (p : Parameters) :
    fixesAngleNotAll p thirdTurn ↔
      (∀ i j : Fin 3, i ≠ j → siteCoeff p.v i j = 0) ∧
      (∀ i k j l : Fin 3, (i.val + k.val) % 3 ≠ (j.val + l.val) % 3 → bondCoeff p.K i k j l = 0) ∧
      (∃ i k j l : Fin 3, i.val + k.val ≠ j.val + l.val ∧ bondCoeff p.K i k j l ≠ 0) := by
  have n : (∃ t, ¬rotationFixes p t) ↔ ¬u1 p := by simp only [u1, not_forall]
  rw [fixesAngleNotAll, n, fixes_thirdTurn_iff, third_iff_charge, u1_iff_charge]
  have ne (i j : Fin 3) : i.val ≠ j.val ↔ i ≠ j := not_congr Fin.val_inj
  simp only [preservesCharge, Nat.mod_eq_of_lt (Fin.isLt _), id_eq, ne]
  constructor
  · rintro ⟨⟨a, b⟩, h⟩
    refine ⟨a, b, ?_⟩
    by_contra! he
    exact h ⟨a, he⟩
  · rintro ⟨a, b, i, k, j, l, hij, h⟩
    exact ⟨⟨a, b⟩, fun c => h (c.2 i k j l hij)⟩

theorem not_preservesCharge_iff {α : Type*} (q : ℕ → α) (p : Parameters) :
    ¬preservesCharge q p ↔
      (∃ i j : Fin 3, q i.val ≠ q j.val ∧ siteCoeff p.v i j ≠ 0) ∨
      ∃ i k j l : Fin 3, q (i.val + k.val) ≠ q (j.val + l.val) ∧ bondCoeff p.K i k j l ≠ 0 := by
  rw [preservesCharge, not_and_or]
  push Not
  rfl

theorem fixes_half_not_all_iff (p : Parameters) :
    fixesAngleNotAll p halfTurn ↔ preservesCharge (fun j => j % 2) p ∧ ¬preservesCharge id p := by
  have n : (∃ t, ¬rotationFixes p t) ↔ ¬u1 p := by simp only [u1, not_forall]
  rw [fixesAngleNotAll, fixes_halfTurn_iff, n, pi_iff_charge, u1_iff_charge]

theorem breaksBoth_iff (p : Parameters) :
    breaksBoth p ↔ ¬preservesCharge (fun j => j % 2) p ∧ ¬preservesCharge (fun j => j % 3) p := by
  rw [breaksBoth, fixes_halfTurn_iff, fixes_thirdTurn_iff, pi_iff_charge, third_iff_charge]

theorem symmetricMultipolar_iff (p : Parameters) :
    symmetricMultipolar p ↔ (∀ i j, p.K i j = p.K j i) ∧
      ∃ i j, (3 ≤ i.val ∨ 3 ≤ j.val) ∧ p.K i j ≠ 0 := by
  rw [symmetricMultipolar, ← Matrix.ext_iff, bilinear]
  push Not
  rfl

theorem nonsymmetricExchange_iff (p : Parameters) :
    nonsymmetricExchange p ↔ ∃ i j, p.K i j ≠ p.K j i := by
  rw [nonsymmetricExchange, ne_eq, ← Matrix.ext_iff]
  push Not
  rfl

theorem spinBasis_t5_nsmul (Z : Spin.Mat 2) :
    (3 : ℕ) • Z ^ 2 - (2 : ℕ) • (1 : Spin.Mat 2) =
    (3 : ℂ) • Z ^ 2 - (2 : ℂ) • (1 : Spin.Mat 2) := by
  rw [ofNat_smul_eq_nsmul ℂ, ofNat_smul_eq_nsmul ℂ]

theorem spinBasis_t5_numeral (Z : Spin.Mat 2) :
    3 * Z ^ 2 - 2 = (3 : ℂ) • Z ^ 2 - (2 : ℂ) • (1 : Spin.Mat 2) := by
  rw [← spinBasis_t5_nsmul, nsmul_eq_mul, nsmul_eq_mul]
  norm_num

end

end Lean4QIntegrability.SpinOneNearestNeighbor
