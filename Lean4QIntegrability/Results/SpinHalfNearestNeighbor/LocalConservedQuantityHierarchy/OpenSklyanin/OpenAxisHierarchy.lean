module

public import Lean4QIntegrability.Criteria.LocalConservedQuantityHierarchy.Basic
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial.AxisHamiltonian
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin.OpenFront
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Conjugation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Open free-end local conserved quantity hierarchies for diagonal eight-vertex/six-vertex
families (`openDiag_satisfies`) and for chiral axial-field families (`chiralAxis_satisfies_openFree`)
via the exact site-dependent single-site diagonal unitary `⊗_{j=0}^{N-1} diag(1, ω^j)`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open ChiralFullRankAxial (chiralAxis)
open XXZAxialField (axisParameters)
open NoHigherLocalCharges.IsingMixed (tensor_one)

/-- Every diagonal open-chain spin-1/2 model with `x ≠ 0`, `y ≠ 0`, `x + y ≠ 0`, and either
zero field (`b_z = 0`) or uniaxial symmetry (`x = y`) satisfies `LocalConservedQuantityHierarchy`
with exact charge ranges `4, 6, 8, ...` and thresholds `4a + 4`. -/
public theorem openDiag_satisfies (p : Parameters) (x y t bz : ℝ)
    (hJ : p.J = Matrix.diagonal ![x, y, t]) (hb : p.b = ![0, 0, bz])
    (hx : x ≠ 0) (hy : y ≠ 0) (hsum : x + y ≠ 0) (hfield : bz = 0 ∨ x = y) :
    Satisfies (openFree.family p) := by
  classical
  let g : ℝ := (x - y) / (x + y)
  let z : ℝ := 2 * t / (x + y)
  have hpair : (x + y) * g = x - y := by dsimp [g]; field_simp
  have haxial : (x + y) * z = 2 * t := by dsimp [z]; field_simp
  have hplus : 1 + g ≠ 0 := by
    intro h; apply hx; linear_combination ((x + y) * h - hpair) / 2
  have hminus : 1 - g ≠ 0 := by
    intro h; apply hy; linear_combination ((x + y) * h + hpair) / 2
  have hgeneric : (g : ℂ) ^ 2 ≠ 1 := by
    have hr : g ^ 2 ≠ 1 := fun e => (mul_ne_zero hplus hminus) (by nlinarith)
    intro hc; apply hr; exact_mod_cast hc
  have hcond : bz = 0 ∨ g = 0 := by
    rcases hfield with hbz | hxy
    · exact Or.inl hbz
    · exact Or.inr (by simp [g, hxy])
  have htwo : EventualRangeBound (openFree.family p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .openFree p N⟩
  have hfin : ∃ s, EventualRangeBound (openFree.family p) s := ⟨2, htwo⟩
  have hleast : Nat.find hfin ≤ 2 := Nat.find_min' hfin htwo
  refine ⟨Nat.find hfin, ⟨Nat.find_spec hfin, fun _ hs => Nat.find_min hfin hs⟩,
    fun a => 2 * a + 2, fun a => 2 * (2 * a + 2), by dsimp; omega,
    fun a _ => ⟨by dsimp; omega, le_rfl⟩, fun N _ => ?_⟩
  refine ⟨fun a => openCharge (g : ℂ) (z : ℂ) N (2 * a.val), fun a => ?_, fun a c => ?_⟩
  · have hroom : 2 * (2 * a.val + 2) ≤ N := a.2.2
    have hN2 : 2 ≤ N := by have := a.2.1; omega
    refine ⟨openCharge_isHermitian g z hgeneric N (2 * a.val),
      ⟨openCharge_mem_rangeLE (g : ℂ) (z : ℂ) N (2 * a.val),
        openCharge_commute_hamiltonian p x y t bz hJ hb g z hpair haxial hgeneric hcond hN2 (2 * a.val)⟩,
      openCharge_not_mem_rangeLE (g : ℂ) (z : ℂ) (by exact_mod_cast hplus)
        (by exact_mod_cast hminus) hroom⟩
  · exact openCharge_commute (g : ℂ) (z : ℂ) hgeneric N (2 * a.val) (2 * c.val)

/-! ### Open-chain site-dependent diagonal unitary for `chiralFullRankAxial` -/

private def phaseMat (w : ℂ) : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, w]

private theorem phaseMat_mul (u v : ℂ) : phaseMat u * phaseMat v = phaseMat (u * v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phaseMat, Matrix.mul_apply, Fin.sum_univ_two]

private theorem phaseMat_one : phaseMat 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phaseMat]

private theorem phaseMat_conjTranspose (w : ℂ) :
    (phaseMat w).conjTranspose = phaseMat (star w) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [phaseMat]

private noncomputable def siteTwist {N : ℕ} (w : ℂ) (Q : Op (Fin 2) (Fin N)) : Op (Fin 2) (Fin N) :=
  Op.tensor (fun j : Fin N => phaseMat (w ^ j.val)) * Q *
    Op.tensor (fun j : Fin N => phaseMat ((w⁻¹) ^ j.val))

private theorem siteTwist_inv_mul {N : ℕ} {w : ℂ} (hw : w ≠ 0) :
    Op.tensor (fun j : Fin N => phaseMat (w ^ j.val)) *
      Op.tensor (fun j : Fin N => phaseMat ((w⁻¹) ^ j.val)) = 1 := by
  rw [Op.tensor_mul]
  have hfun : (fun j : Fin N => phaseMat (w ^ j.val) * phaseMat ((w⁻¹) ^ j.val)) =
      fun _ => (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    funext j
    rw [phaseMat_mul, ← mul_pow, mul_inv_cancel₀ hw, one_pow, phaseMat_one]
  rw [hfun, tensor_one]

private theorem siteTwist_mul_inv {N : ℕ} {w : ℂ} (hw : w ≠ 0) :
    Op.tensor (fun j : Fin N => phaseMat ((w⁻¹) ^ j.val)) *
      Op.tensor (fun j : Fin N => phaseMat (w ^ j.val)) = 1 := by
  simpa only [inv_inv] using siteTwist_inv_mul (N := N) (inv_ne_zero hw)

private theorem siteTwist_add {N : ℕ} (w : ℂ) (A B : Op (Fin 2) (Fin N)) :
    siteTwist w (A + B) = siteTwist w A + siteTwist w B := by
  simp only [siteTwist, mul_add, add_mul]

private theorem siteTwist_smul {N : ℕ} (w c : ℂ) (A : Op (Fin 2) (Fin N)) :
    siteTwist w (c • A) = c • siteTwist w A := by
  simp only [siteTwist, Matrix.mul_smul, Matrix.smul_mul]

private theorem siteTwist_one {N : ℕ} {w : ℂ} (hw : w ≠ 0) :
    siteTwist w (1 : Op (Fin 2) (Fin N)) = 1 := by
  simp only [siteTwist, mul_one, siteTwist_inv_mul hw]

private theorem siteTwist_mul {N : ℕ} {w : ℂ} (hw : w ≠ 0) (A B : Op (Fin 2) (Fin N)) :
    siteTwist w (A * B) = siteTwist w A * siteTwist w B := by
  simp only [siteTwist, mul_assoc]
  rw [← mul_assoc (Op.tensor (fun j : Fin N => phaseMat ((w⁻¹) ^ j.val))),
    siteTwist_mul_inv hw, one_mul]

private theorem siteTwist_inv {N : ℕ} {w : ℂ} (hw : w ≠ 0) (A : Op (Fin 2) (Fin N)) :
    siteTwist w⁻¹ (siteTwist w A) = A := by
  simp only [siteTwist, inv_inv, mul_assoc, siteTwist_mul_inv hw, mul_one]
  rw [← mul_assoc, siteTwist_mul_inv hw, one_mul]

private theorem siteTwist_isHermitian {N : ℕ} {w : ℂ} (hunit : star w = w⁻¹)
    {A : Op (Fin 2) (Fin N)} (hA : A.IsHermitian) :
    (siteTwist w A).IsHermitian := by
  have hct (u : ℂ) :
      (Op.tensor (fun j : Fin N => phaseMat (u ^ j.val))).conjTranspose =
        Op.tensor (fun j : Fin N => phaseMat ((star u) ^ j.val)) := by
    ext s t
    simp only [Matrix.conjTranspose_apply, Op.tensor_apply, star_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    have h := congrFun (congrFun (phaseMat_conjTranspose (u ^ j.val)) (s j)) (t j)
    simpa [star_pow] using h
  have hs1 : star w = w⁻¹ := hunit
  have hs2 : star w⁻¹ = w := by rw [star_inv₀, hunit, inv_inv]
  change (siteTwist w A).conjTranspose = siteTwist w A
  rw [siteTwist, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hct, hct, hs1, hs2,
    hA.eq, mul_assoc]

private theorem siteTwist_embed_shift_general {N m : ℕ} {w : ℂ} (hw : w ≠ 0)
    (hm : m ≤ N) (j : Fin N) (hj : j.val + m ≤ N) (B : Op (Fin 2) (Fin m)) :
    siteTwist w (Op.embed (Chain.shift j hm) B) =
      Op.embed (Chain.shift j hm)
        (Op.tensor (fun i : Fin m => phaseMat (w ^ (j.val + i.val))) * B *
          Op.tensor (fun i : Fin m => phaseMat ((w⁻¹) ^ (j.val + i.val)))) := by
  let e := Chain.shift j hm
  have hfull : B ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix m)) := by
    rw [PauliWord.span_all]; exact Submodule.mem_top
  induction hfull using Submodule.span_induction with
  | zero => simp [siteTwist, Op.embed_zero]
  | add X Y _ _ hX hY =>
    rw [Op.embed_add, siteTwist_add, hX, hY, mul_add, add_mul, Op.embed_add]
  | smul c X _ hX =>
    rw [Op.embed_smul, siteTwist_smul, hX, mul_smul_comm, smul_mul_assoc, Op.embed_smul]
  | mem X hX =>
    obtain ⟨v, rfl⟩ := hX
    let f : Fin N → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
      if h : ∃ i : Fin m, e i = k then (v h.choose).matrix else 1
    have hf : Op.embed e v.matrix = Op.tensor f := by
      ext s t
      simp only [Op.embed_apply, PauliWord.matrix, PauliString.toOp, Op.tensor_apply,
        Function.comp_apply]
      split_ifs with hagree
      · apply Fintype.prod_of_injective e e.injective
        · intro k hk
          have hnex : ¬ ∃ i : Fin m, e i = k := fun ⟨i, hi⟩ => hk ⟨i, hi⟩
          simp [f, hnex, hagree k (fun a ha => hk ⟨a, ha⟩)]
        · intro i
          simp [f]
      · push Not at hagree
        obtain ⟨k, hk, hne⟩ := hagree
        have hnex : ¬ ∃ i : Fin m, e i = k := fun ⟨i, hi⟩ => hk i hi
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [f, hnex, hne])
    rw [hf, siteTwist, Op.tensor_mul, Op.tensor_mul,
      show v.matrix = Op.tensor (fun i : Fin m => (v i).matrix) from rfl,
      Op.tensor_mul, Op.tensor_mul]
    ext s t
    simp only [Op.embed_apply, Op.tensor_apply, Function.comp_apply]
    split_ifs with hagree
    · symm
      apply Fintype.prod_of_injective e e.injective
      · intro k hk
        have hnex : ¬ ∃ i : Fin m, e i = k := fun ⟨i, hi⟩ => hk ⟨i, hi⟩
        simp only [f, hnex, ↓reduceDIte, mul_one, phaseMat_mul, ← mul_pow,
          mul_inv_cancel₀ hw, one_pow, phaseMat_one, Matrix.one_apply,
          hagree k (fun a ha => hk ⟨a, ha⟩), ↓reduceIte]
      · intro i
        have hex : ∃ a : Fin m, e a = e i := ⟨i, rfl⟩
        simp only [f, hex, ↓reduceDIte, e.injective hex.choose_spec]
        have hval : (e i).val = j.val + i.val := by
          change (j.val + i.val) % N = j.val + i.val
          exact Nat.mod_eq_of_lt (by have := i.isLt; omega)
        rw [hval]
    · push Not at hagree
      obtain ⟨k, hk, hne⟩ := hagree
      have hnex : ¬ ∃ i : Fin m, e i = k := fun ⟨i, hi⟩ => hk i hi
      refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
      simp [f, hnex, phaseMat_mul, mul_inv_cancel₀ (pow_ne_zero _ hw), phaseMat_one, hne]

private theorem siteTwist_mem_rangeLE {N r : ℕ} {w : ℂ} (hw : w ≠ 0)
    {A : Op (Fin 2) (Fin N)} (hA : A ∈ Chain.rangeLE (Fin 2) .openFree N r) :
    siteTwist w A ∈ Chain.rangeLE (Fin 2) .openFree N r := by
  induction hA using Submodule.span_induction with
  | zero => simp [siteTwist]
  | add X Y _ _ hX hY => rw [siteTwist_add]; exact Submodule.add_mem _ hX hY
  | smul c X _ hX => rw [siteTwist_smul]; exact Submodule.smul_mem _ c hX
  | mem X hX =>
    rcases hX with rfl | ⟨m, hmN, hmr, j, hj, B, rfl⟩
    · rw [siteTwist_one hw]; exact Chain.one_mem_rangeLE
    · simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [siteTwist_embed_shift_general hw hmN j hj B]
      exact Chain.embed_shift_mem_rangeLE hmN hmr (by simp [Boundary.starts]; omega) _

private theorem sum_fin2_spin (f : (Fin 2 → Fin 2) → ℂ) :
    ∑ x : Fin 2 → Fin 2, f x = f ![0, 0] + f ![0, 1] + f ![1, 0] + f ![1, 1] := by
  rw [Fintype.sum_equiv (finTwoArrowEquiv (Fin 2)) f (fun p => f ![p.1, p.2]) (fun x => by
    congr 1; funext i; fin_cases i <;> rfl)]
  simp [Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]

private theorem siteTwist_bond_chiral {J x d : ℝ} (K b : ℝ) {w : ℂ} (hw : w ≠ 0) (k : ℕ)
    (hpos : w * (J : ℂ) = (x : ℂ) + Complex.I * d)
    (hneg : w⁻¹ * (J : ℂ) = (x : ℂ) - Complex.I * d) :
    Op.tensor (fun i : Fin 2 => phaseMat (w ^ (k + i.val))) *
        bondDensity (axisParameters J K b) *
        Op.tensor (fun i : Fin 2 => phaseMat ((w⁻¹) ^ (k + i.val))) =
      bondDensity (chiralAxis x d K b) := by
  have hneg' : (J : ℂ) = w * ((x : ℂ) - Complex.I * d) := by
    calc (J : ℂ) = w * (w⁻¹ * J) := by rw [← mul_assoc, mul_inv_cancel₀ hw, one_mul]
      _ = w * ((x : ℂ) - Complex.I * d) := by rw [hneg]
  ext s t
  have vec (v : Fin 2 → Fin 2) : ∃ a b, v = ![a, b] := by
    refine ⟨v 0, v 1, funext fun i => ?_⟩
    fin_cases i <;> rfl
  obtain ⟨a, b, rfl⟩ := vec s
  obtain ⟨c, e, rfl⟩ := vec t
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases e <;>
    simp [Op.tensor_apply, Fin.prod_univ_two, phaseMat, bondDensity,
      axisParameters, chiralAxis, Matrix.diagonal, axis, Fin.sum_univ_three,
      PauliString.toOp, Pauli.matrix, Matrix.mul_apply, sum_fin2_spin, pow_succ]
  all_goals
    field_simp [hw]
  all_goals
    first
    | linear_combination 2 * hpos
    | linear_combination 2 * hneg'

private theorem siteTwist_hamiltonian_chiral {J x d : ℝ} (K b : ℝ) {w : ℂ} (hw : w ≠ 0)
    (hpos : w * (J : ℂ) = (x : ℂ) + Complex.I * d)
    (hneg : w⁻¹ * (J : ℂ) = (x : ℂ) - Complex.I * d) (N : ℕ) :
    siteTwist w (hamiltonian .openFree (axisParameters J K b) N) =
      hamiltonian .openFree (chiralAxis x d K b) N := by
  have hb_eq : ∀ j : Fin N, siteTwist w (Op.site (Pauli.matrix .Z) j) =
      Op.site (Pauli.matrix .Z) j := by
    intro j
    rw [siteTwist, Op.site, Op.tensor_mul, Op.tensor_mul]
    congr 1; funext k
    by_cases hkj : k = j
    · subst hkj; rw [Function.update_self]
      ext a c; fin_cases a <;> fin_cases c <;>
        simp [phaseMat, Pauli.matrix, Matrix.mul_apply, Fin.sum_univ_two,
          mul_inv_cancel₀ (pow_ne_zero _ hw)]
    · simp [Function.update_of_ne hkj, phaseMat_mul, mul_inv_cancel₀ (pow_ne_zero _ hw),
        phaseMat_one]
  have hsum : ∀ (s : Finset (Fin N)) (f : Fin N → Op (Fin 2) (Fin N)),
      siteTwist w (∑ j ∈ s, f j) = ∑ j ∈ s, siteTwist w (f j) := by
    intro s f; classical
    induction s using Finset.induction_on with
    | empty => simp [siteTwist]
    | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, siteTwist_add, ih]
  unfold hamiltonian
  rw [siteTwist_add]
  congr 1
  · by_cases hN : 2 ≤ N
    · simp only [dite_eq_left hN, Chain.translationSum]
      rw [hsum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      rw [siteTwist_embed_shift_general hw hN j hj, siteTwist_bond_chiral K b hw j.val hpos hneg]
    · simp [dite_eq_right hN, siteTwist]
  · simp only [Fin.sum_univ_three, axisParameters, chiralAxis, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Complex.ofReal_zero,
      zero_smul, zero_add, show axis 2 = Pauli.Z from rfl]
    rw [siteTwist_smul, hsum]
    refine congrArg _ (Finset.sum_congr rfl fun j _ => hb_eq j)

/-- Every canonical chiral axial-field open chain (`d ≠ 0`) satisfies
`LocalConservedQuantityHierarchy`, transported from `axisParameters √(x² + d²) K b`
by the exact site-dependent single-site diagonal unitary `⊗_{j=0}^{N-1} diag(1, ω^j)`. -/
public theorem chiralAxis_satisfies_openFree (x d K b : ℝ) (hd : d ≠ 0) :
    Satisfies (openFree.family (chiralAxis x d K b)) := by
  let J : ℝ := Real.sqrt (x ^ 2 + d ^ 2)
  have hsq_pos : 0 < x ^ 2 + d ^ 2 := add_pos_of_nonneg_of_pos (sq_nonneg x) (sq_pos_of_ne_zero hd)
  have hJ_pos : 0 < J := Real.sqrt_pos.mpr hsq_pos
  have hJ_ne : J ≠ 0 := hJ_pos.ne'
  have hJ_c : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ_ne
  have hJ_sq : (J : ℂ) ^ 2 = (x : ℂ) ^ 2 + (d : ℂ) ^ 2 := by
    have h := Real.sq_sqrt hsq_pos.le; exact_mod_cast h
  let w : ℂ := ((x : ℂ) + Complex.I * d) / (J : ℂ)
  have hpos : w * (J : ℂ) = (x : ℂ) + Complex.I * d := div_mul_cancel₀ _ hJ_c
  have hprod : ((x : ℂ) + Complex.I * d) * ((x : ℂ) - Complex.I * d) = (J : ℂ) ^ 2 := by
    rw [hJ_sq]; linear_combination -(d : ℂ) ^ 2 * Complex.I_sq
  have hw_ne : w ≠ 0 := by
    intro h0
    have hnum : (x : ℂ) + Complex.I * d = 0 := by simpa [h0] using hpos.symm
    rw [hnum, zero_mul] at hprod
    exact pow_ne_zero 2 hJ_c hprod.symm
  have hinv_eq : w⁻¹ = ((x : ℂ) - Complex.I * d) / (J : ℂ) := by
    apply inv_eq_of_mul_eq_one_right
    dsimp only [w]
    rw [div_mul_div_comm, hprod, sq, div_self (mul_ne_zero hJ_c hJ_c)]
  have hneg : w⁻¹ * (J : ℂ) = (x : ℂ) - Complex.I * d := by
    rw [hinv_eq, div_mul_cancel₀ _ hJ_c]
  have hunit : star w = w⁻¹ := by
    rw [hinv_eq]
    simp [w, Complex.conj_I]
    ring
  have hbase : Satisfies (openFree.family (axisParameters J K b)) :=
    openDiag_satisfies (axisParameters J K b) J J K b rfl rfl hJ_ne hJ_ne (by linarith) (Or.inr rfl)
  have hmem {N s : ℕ} (A : Op (Fin 2) (Fin N)) :
      siteTwist w A ∈ Chain.rangeLE (Fin 2) .openFree N s ↔
        A ∈ Chain.rangeLE (Fin 2) .openFree N s :=
    ⟨fun h => by simpa only [siteTwist_inv hw_ne] using siteTwist_mem_rangeLE (inv_ne_zero hw_ne) h,
      siteTwist_mem_rangeLE hw_ne⟩
  have hrange (s : ℕ) :
      EventualRangeBound (openFree.family (chiralAxis x d K b)) s ↔
        EventualRangeBound (openFree.family (axisParameters J K b)) s := by
    constructor <;> rintro ⟨B, hB⟩ <;> refine ⟨B, fun N hN hBN => ?_⟩
    · change hamiltonian .openFree (axisParameters J K b) N ∈ Chain.rangeLE (Fin 2) .openFree N s
      exact (hmem _).mp (by rw [siteTwist_hamiltonian_chiral K b hw_ne hpos hneg N]; exact hB N hN hBN)
    · change hamiltonian .openFree (chiralAxis x d K b) N ∈ Chain.rangeLE (Fin 2) .openFree N s
      rw [← siteTwist_hamiltonian_chiral K b hw_ne hpos hneg N]
      exact (hmem _).mpr (hB N hN hBN)
  obtain ⟨r, hr, size, threshold, first, grow, charges⟩ := hbase
  refine ⟨r, ⟨(hrange r).mpr hr.1, fun s hs h => hr.2 s hs ((hrange s).mp h)⟩,
    size, threshold, first, grow, fun N hN => ?_⟩
  obtain ⟨Q, hQ, hcomm⟩ := charges N hN
  let Q' : Available threshold N → Op (Fin 2) (Fin N) := Q
  refine ⟨fun a => siteTwist w (Q' a), fun a => ?_, fun a c => ?_⟩
  · obtain ⟨hherm, ⟨hloc, hch⟩, hout⟩ := hQ a
    have hch' : Commute (hamiltonian .openFree (axisParameters J K b) N) (Q' a) := hch
    refine ⟨siteTwist_isHermitian hunit hherm, ⟨(hmem _).mpr hloc, ?_⟩,
      fun h => hout ((hmem _).mp h)⟩
    change Commute (hamiltonian .openFree (chiralAxis x d K b) N) (siteTwist w (Q' a))
    rw [← siteTwist_hamiltonian_chiral K b hw_ne hpos hneg N, Commute, SemiconjBy,
      ← siteTwist_mul hw_ne, ← siteTwist_mul hw_ne]
    exact congrArg (siteTwist w) hch'.eq
  · have hcomm' : Commute (Q' a) (Q' c) := hcomm a c
    change siteTwist w (Q' a) * siteTwist w (Q' c) = siteTwist w (Q' c) * siteTwist w (Q' a)
    rw [← siteTwist_mul hw_ne, ← siteTwist_mul hw_ne]
    exact congrArg (siteTwist w) hcomm'.eq

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin
