module

public import Lean4QIntegrability.Tasks.Specializations.SpinOneNearestNeighbor
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Proofs of all 27 registered parameter-subdomain specializations on `SpinOneNearestNeighbor`
(6 on `openFree` and 21 on `periodic`). Every specialization uses the identity parameter map
via `Model.Specializes.of_subset`. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.Specializations

open Lean4QIntegrability.SpinOneNearestNeighbor

private abbrev Site := Spin.Mat 2

/-! ### Helper lemmas for projectors and diagonal matrices -/

private theorem diagonalPotential_of_zero {p : Parameters} (hv : p.v = 0) :
    diagonalPotential p := fun i _ _ => by simp [hv]

private theorem onlyV5_of_zero {p : Parameters} (hv : p.v = 0) :
    onlyV5 p := fun i _ => by simp [hv]

private theorem diagonalPotential_of_onlyV5 {p : Parameters} (hv : onlyV5 p) :
    diagonalPotential p := fun i _ h4 => hv i h4

private theorem diag_onlyV5 {h : ℝ} : onlyV5 ⟨0, diagonalField 0 h⟩ := by
  intro i hi
  fin_cases i <;> simp_all [diagonalField]

private theorem axis_e2 : axis (fun a : Fin 8 => if a = 2 then (1 : ℝ) else 0) = generator 2 := by
  rw [axis, Finset.sum_eq_single 2]
  · simp
  · intro a _ ha; simp [ha]
  · simp

private theorem potential_eq_sum24 {p : Parameters} (hd : diagonalPotential p) :
    potential p = (p.v 2 : ℂ) • generator 2 + (p.v 4 : ℂ) • generator 4 := by
  rw [potential, Fin.sum_univ_eight]
  simp only [hd 0 (by decide) (by decide), hd 1 (by decide) (by decide),
    hd 3 (by decide) (by decide), hd 5 (by decide) (by decide),
    hd 6 (by decide) (by decide), hd 7 (by decide) (by decide),
    Complex.ofReal_zero, zero_smul, zero_add, add_zero]

private theorem potential_eq_sum34 {p : Parameters} (hd : ∀ i : Fin 8, i ≠ 3 → i ≠ 4 → p.v i = 0) :
    potential p = (p.v 3 : ℂ) • generator 3 + (p.v 4 : ℂ) • generator 4 := by
  rw [potential, Fin.sum_univ_eight]
  simp only [hd 0 (by decide) (by decide), hd 1 (by decide) (by decide),
    hd 2 (by decide) (by decide), hd 5 (by decide) (by decide),
    hd 6 (by decide) (by decide), hd 7 (by decide) (by decide),
    Complex.ofReal_zero, zero_smul, zero_add, add_zero]

private noncomputable def proj0 : Site := Matrix.diagonal ![1, 0, 0]
private noncomputable def proj1 : Site := Matrix.diagonal ![0, 1, 0]

private theorem proj0_herm : proj0.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]

private theorem proj0_idem : proj0 * proj0 = proj0 := by
  rw [proj0, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; fin_cases i <;> simp

private theorem proj0_ne_zero : proj0 ≠ 0 := fun h => by
  have := congrArg (fun M : Site => M 0 0) h; simp [proj0] at this

private theorem proj0_ne_one : proj0 ≠ 1 := fun h => by
  have := congrArg (fun M : Site => M 1 1) h; simp [proj0] at this

private theorem proj0_comm_gen2 : Commute proj0 (generator 2) := by
  rw [Commute, SemiconjBy, proj0]
  change Matrix.diagonal ![1, 0, 0] * Spin.sz 2 = Spin.sz 2 * Matrix.diagonal ![1, 0, 0]
  rw [Spin.sz, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; ring

private theorem proj0_comm_gen4 : Commute proj0 (generator 4) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [proj0, generator, Matrix.diagonal_mul, Matrix.mul_diagonal]

private theorem proj1_herm : proj1.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj1]

private theorem proj1_idem : proj1 * proj1 = proj1 := by
  rw [proj1, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; fin_cases i <;> simp

private theorem proj1_ne_zero : proj1 ≠ 0 := fun h => by
  have := congrArg (fun M : Site => M 1 1) h; simp [proj1] at this

private theorem proj1_ne_one : proj1 ≠ 1 := fun h => by
  have := congrArg (fun M : Site => M 0 0) h; simp [proj1] at this

private theorem proj1_comm_gen2 : Commute proj1 (generator 2) := by
  rw [Commute, SemiconjBy, proj1]
  change Matrix.diagonal ![0, 1, 0] * Spin.sz 2 = Spin.sz 2 * Matrix.diagonal ![0, 1, 0]
  rw [Spin.sz, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; ring

private theorem proj1_comm_gen3 : Commute proj1 (generator 3) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [proj1, generator, Matrix.diagonal_mul, Matrix.mul_diagonal]

private theorem proj1_comm_gen4 : Commute proj1 (generator 4) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [proj1, generator, Matrix.diagonal_mul, Matrix.mul_diagonal]

/-! ### Subset inclusions -/

private theorem classicalIsing_sub_blumeCapel {p : Parameters} (hp : classicalIsing p) :
    blumeCapel p :=
  ⟨hp.1, hp.2.1, fun i h2 _ => hp.2.2 i h2⟩

private theorem blumeCapel_sub_classicalDiagonal {p : Parameters} (hp : blumeCapel p) :
    classicalDiagonal p :=
  ⟨fun i j hij => hp.2.1 i j fun h => hij (by rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact ⟨Or.inl rfl, Or.inl rfl⟩),
    hp.2.2⟩

private theorem beg_sub_classicalDiagonal {p : Parameters} (hp : beg p) :
    classicalDiagonal p := by
  refine ⟨fun i j hij => hp.2.1 i j ?_ ?_, hp.2.2⟩
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hij ⟨Or.inl rfl, Or.inl rfl⟩
  · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; exact hij ⟨Or.inr rfl, Or.inr rfl⟩

private theorem blumeCapel_sub_rankOneCommonProjector {p : Parameters} (hp : blumeCapel p) :
    rankOneCommonProjector p := by
  let n : Fin 8 → ℝ := fun a => if a = 2 then 1 else 0
  refine ⟨p.K 2 2, n, hp.1, fun a ha => by simp [n, show a ≠ 2 by omega], ?_, ?_,
    proj0, proj0_herm, proj0_idem, proj0_ne_zero, proj0_ne_one, ?_, ?_⟩
  · simp [n, ite_pow]
  · intro a b
    by_cases h : (a, b) = (2, 2)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [n]
    · rw [hp.2.1 a b h]
      by_cases ha : a = 2
      · subst ha; have hb : b ≠ 2 := fun hb => h (by subst hb; rfl); simp [n, hb]
      · simp [n, ha]
  · rw [axis_e2]; exact proj0_comm_gen2
  · rw [potential_eq_sum24 hp.2.2]
    exact (proj0_comm_gen2.smul_right _).add_right (proj0_comm_gen4.smul_right _)

private theorem quadraticIsing_sub_rankOneCommonProjector {p : Parameters} (hp : quadraticIsing p) :
    rankOneCommonProjector p := by
  let n : Fin 8 → ℝ := fun a => if a = 2 then 1 else 0
  have hK22 : p.K 2 2 ≠ 0 := left_ne_zero_of_mul hp.1
  refine ⟨p.K 2 2, n, hK22, fun a ha => by simp [n, show a ≠ 2 by omega], ?_, ?_,
    proj1, proj1_herm, proj1_idem, proj1_ne_zero, proj1_ne_one, ?_, ?_⟩
  · simp [n, ite_pow]
  · intro a b
    by_cases h : (a, b) = (2, 2)
    · rcases Prod.mk.inj h with ⟨rfl, rfl⟩; simp [n]
    · rw [hp.2.1 a b h]
      by_cases ha : a = 2
      · subst ha; have hb : b ≠ 2 := fun hb => h (by subst hb; rfl); simp [n, hb]
      · simp [n, ha]
  · rw [axis_e2]; exact proj1_comm_gen2
  · rw [potential_eq_sum34 hp.2.2]
    exact (proj1_comm_gen3.smul_right _).add_right (proj1_comm_gen4.smul_right _)

private theorem kitaev_sub_kitaevD {p : Parameters} (hp : kitaev p) : kitaevD p :=
  ⟨hp.1, hp.2.1, onlyV5_of_zero hp.2.2⟩

private theorem blbqNegative_sub_blbqDNegative {p : Parameters} (hp : blbqNegative p) :
    blbqDNegative p := by
  obtain ⟨x, y, hK, hv, h1, h2, h3⟩ := hp
  exact ⟨x, y, hK, onlyV5_of_zero hv, h3, Or.inr ⟨h2, h1⟩⟩

private theorem blbq_smul_eq (t x y : ℝ) : t • blbqExchange x y = blbqExchange (t * x) (t * y) := by
  rw [blbqExchange, blbqExchange, ← Matrix.diagonal_smul]
  congr 1; funext i; fin_cases i <;> simp [mul_div_assoc]

private theorem heisenbergD_sub_blbqDNegative {p : Parameters} (hp : heisenbergD p) :
    blbqDNegative p := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  refine ⟨t, 0, ?_, hv, by simpa using ht, Or.inr ⟨by simpa using ht, by simpa using ht⟩⟩
  simpa [blbq_smul_eq] using hK

private theorem heisenberg_sub_heisenbergD {p : Parameters} (hp : heisenberg p) :
    heisenbergD p := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  exact ⟨t, ht, hK, onlyV5_of_zero hv⟩

private theorem akltD_sub_blbqDNegative {p : Parameters} (hp : akltD p) :
    blbqDNegative p := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  refine ⟨5 * t, t, ?_, hv, ?_, Or.inr ⟨?_, ?_⟩⟩
  · simpa [blbq_smul_eq, mul_comm] using hK
  · intro h; exact ht (by linarith)
  · intro h; exact ht (by linarith)
  · intro h; exact ht (by linarith)

private theorem aklt_sub_akltD {p : Parameters} (hp : aklt p) : akltD p := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  exact ⟨t, ht, hK, onlyV5_of_zero hv⟩

private theorem tbDNonzero_sub_blbqDNegative {p : Parameters} (hp : tbDNonzero p) :
    blbqDNegative p := by
  obtain ⟨t, ht, hK, hv, hv4⟩ := hp
  refine ⟨-3 * t, t, ?_, hv, ?_, Or.inl hv4⟩
  · simpa [blbq_smul_eq, mul_comm] using hK
  · intro h; exact ht (by linarith)

private theorem pureBiquadraticDNonzero_sub_blbqDNegative {p : Parameters}
    (hp : pureBiquadraticDNonzero p) : blbqDNegative p := by
  obtain ⟨t, ht, hK, hv, hv4⟩ := hp
  refine ⟨-t, t, ?_, hv, ?_, Or.inl hv4⟩
  · simpa [blbq_smul_eq] using hK
  · intro h; exact ht (by linarith)

private theorem ulsD_sub_ulsDiagonal {p : Parameters} (hp : ulsD p) : ulsDiagonal p := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  refine ⟨2 * t, mul_ne_zero (by norm_num) ht, ?_, diagonalPotential_of_onlyV5 hv⟩
  simpa using hK

private theorem uls_sub_ulsD {p : Parameters} (hp : uls p) : ulsD p := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  exact ⟨t, ht, hK, onlyV5_of_zero hv⟩

private theorem uls_sub_perkSchultz {p : Parameters} (hp : uls p) : perkSchultz p := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  refine ⟨-2 * t, 1, by simp [ht], ?_, hv⟩
  rw [hK]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [blbqExchange, orientedBlocks, realBlocks] <;> ring

private theorem tb_sub_hyc6 {p : Parameters} (hp : tb p) : hyc6 p := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  refine ⟨2 * t, -1, 1, mul_ne_zero (by norm_num) ht, Or.inr rfl, by norm_num, by norm_num, ?_, ?_, onlyV5_of_zero hv⟩
  · rw [hK, blbqExchange, axialExchange, ← Matrix.diagonal_smul]
    congr 1; funext i; fin_cases i <;> norm_num <;> ring
  · simp [hv]

private theorem pureBiquadratic_sub_hyc2 {p : Parameters} (hp : pureBiquadratic p) : hyc2 p := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  refine ⟨2 * t, 1, mul_ne_zero (by norm_num) ht, Or.inl rfl, ?_, ?_, onlyV5_of_zero hv⟩
  · rw [hK, blbqExchange, axialExchange, ← Matrix.diagonal_smul]
    congr 1; funext i; fin_cases i <;> norm_num <;> ring
  · simp [hv]

private theorem freeMotzkin_sub_xxc {p : Parameters} (hp : freeMotzkin p) : xxc p := by
  obtain ⟨hK, hv⟩ := hp
  refine ⟨1, 1, one_ne_zero, ?_, ?_⟩
  · simpa using hK
  · simpa using hv

private theorem potts_sub_chiralPotts {p : Parameters} (hp : potts p) : chiralPotts p := by
  obtain ⟨t, ht, hK, hv⟩ := hp
  have hs3 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hcoeff : 2 * (Real.sqrt 3 / 2 * t) / Real.sqrt 3 = t := by field_simp [hs3]
  refine ⟨Real.sqrt 3 / 2 * t, 1, 0, 0, mul_ne_zero (div_ne_zero hs3 (by norm_num)) ht,
    zero_lt_one, by simp, ?_, ?_⟩
  · rw [hK]; simp [hcoeff]
  · rw [hv]; simp [hcoeff]

private theorem wkl_sub_sw1 {p : Parameters} (hp : wkl p) : sw1 p := by
  obtain ⟨x, hxpos, hxne1, hK, _, hv⟩ := hp
  have hx0 : x ≠ 0 := ne_of_gt hxpos
  have h1x : 1 - x ≠ 0 := sub_ne_zero.mpr hxne1.symm
  have hdiag : ∀ i j : Fin 8, i ≠ j → p.K i j = 0 := fun i j hij => by
    rw [hK]; exact Matrix.diagonal_apply_ne _ hij
  have hax : axialTR p := by
    refine ⟨?_, ?_, ?_, fun i j hij _ _ _ _ _ _ => hdiag i j hij, hv⟩
    · simp [hK]
    · simp [hK]
    · simp [hK]
  have hK22 : p.K 2 2 ≠ 0 := by simp [hK, hx0]
  have hK00 : (p.K 0 0, p.K 0 1) ≠ (0, 0) := by simp [hK]
  have hK44 : p.K 4 4 ≠ 0 := by
    rw [hK]
    simp only [Matrix.diagonal_apply_eq, Matrix.cons_val_four, Matrix.head_cons,
      Matrix.tail_cons]
    exact div_ne_zero (pow_ne_zero 2 h1x) (mul_ne_zero (by norm_num) hx0)
  have hK7 : (p.K 7 7, p.K 7 6) = (0, 0) := by simp [hK]
  have hK3 : (p.K 3 3, p.K 3 5) = (0, 0) := by simp [hK]
  exact ⟨⟨hax, hK22, hK00⟩, hK44, hK7, hK3⟩

/-! ### Nonemptiness witnesses -/

private theorem ex_classicalIsing : ∃ p, classicalIsing p := by
  refine ⟨⟨Matrix.of fun i j => if (i, j) = (2, 2) then 1 else 0, 0⟩, ?_, ?_, fun i _ => rfl⟩
  · simp
  · intro i j hij; exact ite_eq_right hij

private theorem ex_blumeCapel : ∃ p, blumeCapel p :=
  let ⟨p, hp⟩ := ex_classicalIsing; ⟨p, classicalIsing_sub_blumeCapel hp⟩

private theorem ex_beg : ∃ p, beg p := by
  refine ⟨⟨Matrix.of fun i j => if (i, j) = (4, 4) then 1 else 0, 0⟩, ?_, ?_, diagonalPotential_of_zero rfl⟩
  · simp
  · intro i j _ h4; exact ite_eq_right h4

private theorem ex_quadraticIsing : ∃ p, quadraticIsing p := by
  refine ⟨⟨Matrix.of fun i j => if (i, j) = (2, 2) then 1 else 0, fun i => if i = 3 then 1 else 0⟩,
    ?_, ?_, ?_⟩
  · simp
  · intro i j hij; exact ite_eq_right hij
  · intro i h3 _; simp [h3]

private theorem ex_kitaev : ∃ p, kitaev p := by
  refine ⟨⟨Matrix.of fun i j => if (i, j) = (0, 1) then 1 else 0, 0⟩, ?_, ?_, rfl⟩
  · simp
  · intro i j hij; exact ite_eq_right hij

private theorem ex_blbqNegative : ∃ p, blbqNegative p :=
  ⟨⟨blbqExchange 1 0, 0⟩, 1, 0, rfl, rfl, by norm_num, by norm_num, by norm_num⟩

private theorem ex_heisenberg : ∃ p, heisenberg p :=
  ⟨⟨(1 : ℝ) • blbqExchange 1 0, 0⟩, 1, one_ne_zero, rfl, rfl⟩

private theorem ex_heisenbergD : ∃ p, heisenbergD p :=
  let ⟨p, hp⟩ := ex_heisenberg; ⟨p, heisenberg_sub_heisenbergD hp⟩

private theorem ex_aklt : ∃ p, aklt p :=
  ⟨⟨(1 : ℝ) • blbqExchange 5 1, 0⟩, 1, one_ne_zero, rfl, rfl⟩

private theorem ex_akltD : ∃ p, akltD p :=
  let ⟨p, hp⟩ := ex_aklt; ⟨p, aklt_sub_akltD hp⟩

private theorem ex_tbDNonzero : ∃ p, tbDNonzero p :=
  ⟨⟨(1 : ℝ) • blbqExchange (-3) 1, diagonalField 0 1⟩, 1, one_ne_zero, rfl, diag_onlyV5, by simp [diagonalField]⟩

private theorem ex_pureBiquadraticDNonzero : ∃ p, pureBiquadraticDNonzero p :=
  ⟨⟨(1 : ℝ) • blbqExchange (-1) 1, diagonalField 0 1⟩, 1, one_ne_zero, rfl, diag_onlyV5, by simp [diagonalField]⟩

private theorem ex_uls : ∃ p, uls p :=
  ⟨⟨(1 : ℝ) • blbqExchange 1 1, 0⟩, 1, one_ne_zero, rfl, rfl⟩

private theorem ex_ulsD : ∃ p, ulsD p :=
  let ⟨p, hp⟩ := ex_uls; ⟨p, uls_sub_ulsD hp⟩

private theorem ex_tb : ∃ p, tb p :=
  ⟨⟨(1 : ℝ) • blbqExchange (-3) 1, 0⟩, 1, one_ne_zero, rfl, rfl⟩

private theorem ex_pureBiquadratic : ∃ p, pureBiquadratic p :=
  ⟨⟨(1 : ℝ) • blbqExchange (-1) 1, 0⟩, 1, one_ne_zero, rfl, rfl⟩

private theorem ex_freeMotzkin : ∃ p, freeMotzkin p :=
  ⟨⟨Matrix.diagonal ![-1 / 2, -1 / 2, 0, 0, -2 / 9, 0, -1 / 2, -1 / 2], diagonalField 0 (-2 / 9)⟩,
    rfl, rfl⟩

private theorem ex_potts : ∃ p, potts p :=
  ⟨⟨(-1 : ℝ) • clockSymm, diagonalField 0 1⟩, 1, one_ne_zero, rfl, rfl⟩

private theorem ex_wkl : ∃ p, wkl p := by
  refine ⟨⟨Matrix.diagonal ![-1, -1, -2, 0, (1 - 2 : ℝ) ^ 2 / (9 * 2), 0, 0, 0],
    diagonalField 0 (-2 * (1 + 2 * 2) * (1 - 2) / (9 * 2))⟩, 2, by norm_num, by norm_num, rfl, ?_, diag_onlyV5⟩
  simp [diagonalField]

/-! ### Open-chain (`openFree`) specializations (6) -/

public theorem openFreeBegToClassicalDiagonal :
    Tasks.Specializations.SpinOneNearestNeighbor.openFree.beg_to_SpinOneNearestNeighbor_classicalDiagonal :=
  Model.Specializes.of_subset ex_beg fun _ => beg_sub_classicalDiagonal

public theorem openFreeBlumeCapelToClassicalDiagonal :
    Tasks.Specializations.SpinOneNearestNeighbor.openFree.blumeCapel_to_SpinOneNearestNeighbor_classicalDiagonal :=
  Model.Specializes.of_subset ex_blumeCapel fun _ => blumeCapel_sub_classicalDiagonal

public theorem openFreeBlumeCapelToRankOneCommonProjector :
    Tasks.Specializations.SpinOneNearestNeighbor.openFree.blumeCapel_to_SpinOneNearestNeighbor_rankOneCommonProjector :=
  Model.Specializes.of_subset ex_blumeCapel fun _ => blumeCapel_sub_rankOneCommonProjector

public theorem openFreeClassicalIsingToBlumeCapel :
    Tasks.Specializations.SpinOneNearestNeighbor.openFree.classicalIsing_to_SpinOneNearestNeighbor_blumeCapel :=
  Model.Specializes.of_subset ex_classicalIsing fun _ => classicalIsing_sub_blumeCapel

public theorem openFreeKitaevToKitaevD :
    Tasks.Specializations.SpinOneNearestNeighbor.openFree.kitaev_to_SpinOneNearestNeighbor_kitaevD :=
  Model.Specializes.of_subset ex_kitaev fun _ => kitaev_sub_kitaevD

public theorem openFreeQuadraticIsingToRankOneCommonProjector :
    Tasks.Specializations.SpinOneNearestNeighbor.openFree.quadraticIsing_to_SpinOneNearestNeighbor_rankOneCommonProjector :=
  Model.Specializes.of_subset ex_quadraticIsing fun _ => quadraticIsing_sub_rankOneCommonProjector

/-! ### Periodic-chain (`periodic`) specializations (21) -/

public theorem periodicAkltDToBlbqDNegative :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.akltD_to_SpinOneNearestNeighbor_blbqDNegative :=
  Model.Specializes.of_subset ex_akltD fun _ => akltD_sub_blbqDNegative

public theorem periodicAkltToAkltD :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.aklt_to_SpinOneNearestNeighbor_akltD :=
  Model.Specializes.of_subset ex_aklt fun _ => aklt_sub_akltD

public theorem periodicBegToClassicalDiagonal :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.beg_to_SpinOneNearestNeighbor_classicalDiagonal :=
  Model.Specializes.of_subset ex_beg fun _ => beg_sub_classicalDiagonal

public theorem periodicBlbqNegativeToBlbqDNegative :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.blbqNegative_to_SpinOneNearestNeighbor_blbqDNegative :=
  Model.Specializes.of_subset ex_blbqNegative fun _ => blbqNegative_sub_blbqDNegative

public theorem periodicBlumeCapelToClassicalDiagonal :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.blumeCapel_to_SpinOneNearestNeighbor_classicalDiagonal :=
  Model.Specializes.of_subset ex_blumeCapel fun _ => blumeCapel_sub_classicalDiagonal

public theorem periodicBlumeCapelToRankOneCommonProjector :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.blumeCapel_to_SpinOneNearestNeighbor_rankOneCommonProjector :=
  Model.Specializes.of_subset ex_blumeCapel fun _ => blumeCapel_sub_rankOneCommonProjector

public theorem periodicClassicalIsingToBlumeCapel :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.classicalIsing_to_SpinOneNearestNeighbor_blumeCapel :=
  Model.Specializes.of_subset ex_classicalIsing fun _ => classicalIsing_sub_blumeCapel

public theorem periodicFreeMotzkinToXxc :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.freeMotzkin_to_SpinOneNearestNeighbor_xxc :=
  Model.Specializes.of_subset ex_freeMotzkin fun _ => freeMotzkin_sub_xxc

public theorem periodicHeisenbergDToBlbqDNegative :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.heisenbergD_to_SpinOneNearestNeighbor_blbqDNegative :=
  Model.Specializes.of_subset ex_heisenbergD fun _ => heisenbergD_sub_blbqDNegative

public theorem periodicHeisenbergToHeisenbergD :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.heisenberg_to_SpinOneNearestNeighbor_heisenbergD :=
  Model.Specializes.of_subset ex_heisenberg fun _ => heisenberg_sub_heisenbergD

public theorem periodicKitaevToKitaevD :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.kitaev_to_SpinOneNearestNeighbor_kitaevD :=
  Model.Specializes.of_subset ex_kitaev fun _ => kitaev_sub_kitaevD

public theorem periodicPottsToChiralPotts :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.potts_to_SpinOneNearestNeighbor_chiralPotts :=
  Model.Specializes.of_subset ex_potts fun _ => potts_sub_chiralPotts

public theorem periodicPureBiquadraticDNonzeroToBlbqDNegative :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.pureBiquadraticDNonzero_to_SpinOneNearestNeighbor_blbqDNegative :=
  Model.Specializes.of_subset ex_pureBiquadraticDNonzero fun _ => pureBiquadraticDNonzero_sub_blbqDNegative

public theorem periodicPureBiquadraticToHyc2 :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.pureBiquadratic_to_SpinOneNearestNeighbor_hyc2 :=
  Model.Specializes.of_subset ex_pureBiquadratic fun _ => pureBiquadratic_sub_hyc2

public theorem periodicQuadraticIsingToRankOneCommonProjector :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.quadraticIsing_to_SpinOneNearestNeighbor_rankOneCommonProjector :=
  Model.Specializes.of_subset ex_quadraticIsing fun _ => quadraticIsing_sub_rankOneCommonProjector

public theorem periodicTbDNonzeroToBlbqDNegative :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.tbDNonzero_to_SpinOneNearestNeighbor_blbqDNegative :=
  Model.Specializes.of_subset ex_tbDNonzero fun _ => tbDNonzero_sub_blbqDNegative

public theorem periodicTbToHyc6 :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.tb_to_SpinOneNearestNeighbor_hyc6 :=
  Model.Specializes.of_subset ex_tb fun _ => tb_sub_hyc6

public theorem periodicUlsDToUlsDiagonal :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.ulsD_to_SpinOneNearestNeighbor_ulsDiagonal :=
  Model.Specializes.of_subset ex_ulsD fun _ => ulsD_sub_ulsDiagonal

public theorem periodicUlsToPerkSchultz :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.uls_to_SpinOneNearestNeighbor_perkSchultz :=
  Model.Specializes.of_subset ex_uls fun _ => uls_sub_perkSchultz

public theorem periodicUlsToUlsD :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.uls_to_SpinOneNearestNeighbor_ulsD :=
  Model.Specializes.of_subset ex_uls fun _ => uls_sub_ulsD

public theorem periodicWklToSw1 :
    Tasks.Specializations.SpinOneNearestNeighbor.periodic.wkl_to_SpinOneNearestNeighbor_sw1 :=
  Model.Specializes.of_subset ex_wkl fun _ => wkl_sub_sw1

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.Specializations
