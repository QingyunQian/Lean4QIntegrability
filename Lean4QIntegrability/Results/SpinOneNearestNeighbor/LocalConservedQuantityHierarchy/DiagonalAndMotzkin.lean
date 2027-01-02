module

public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.OpenFree.ClassicalDiagonal
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.OpenFree.MinimalMotzkinI
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.OpenFree.MinimalMotzkinII
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.ClassicalDiagonal
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.MinimalMotzkinI
public import Lean4QIntegrability.Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Periodic.MinimalMotzkinII
import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-! Commuting local conserved-quantity hierarchies on `classicalDiagonal`, `minimalMotzkinI`,
and `minimalMotzkinII` (both `periodic` and `openFree` boundaries) of `SpinOneNearestNeighbor`.
In each subdomain an explicit nontrivial Hermitian diagonal projector `D` commutes with every
single-site potential and every factor in a decomposition of `bondDensity p`, so the strings
`D₀ ⋯ D_{k-1}` form a mutually commuting Hermitian hierarchy of exact ranges `k ≥ 3`. -/

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.LocalCoordinates

private abbrev Site := Spin.Mat 2

private def nonscalarOp (D : Site) : Prop := ∀ c : ℂ, D ≠ c • (1 : Site)

private def strFactor (D : Site) (k : ℕ) {N : ℕ} (i : Fin N) : Site :=
  if i.val < k then D else 1

private noncomputable def strOp (D : Site) (N k : ℕ) : Op (Fin 3) (Fin N) :=
  Op.tensor (strFactor D k)

private theorem embed_tensor_str {N m : ℕ} (e : Fin m ↪ Fin N) (v : Fin m → Site) :
    Op.embed e (Op.tensor v) = Op.tensor (Function.extend e v fun _ => 1) := by
  classical
  ext s t
  simp only [Op.embed_apply, Op.tensor_apply, Function.comp_apply]
  split_ifs with agrees
  · apply Fintype.prod_of_injective e e.injective
    · intro i hi
      rw [Function.extend_apply' _ _ _ hi, agrees i (fun j eq => hi ⟨j, eq⟩)]
      exact Matrix.one_apply_eq _
    · intro i
      rw [e.injective.extend_apply]
  · push Not at agrees
    obtain ⟨i, outside, different⟩ := agrees
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    have hi : i ∉ Set.range e := fun ⟨j, eq⟩ => outside j eq
    rw [Function.extend_apply' _ _ _ hi]
    simp [different]

private theorem str_mem {N k : ℕ} {D : Site} (bc : Boundary) (h : k ≤ N) (hN : 0 < N) :
    strOp D N k ∈ Chain.rangeLE (Fin 3) bc N k := by
  let j : Fin N := ⟨0, hN⟩
  let e := Chain.shift j h
  have val (i : Fin k) : (e i).val = i.val := by
    simp [e, j, Nat.mod_eq_of_lt (i.isLt.trans_le h)]
  have eq : strFactor D k = Function.extend e (fun _ => D) (fun _ => 1) := by
    funext i
    by_cases hi : i.val < k
    · let a : Fin k := ⟨i.val, hi⟩
      have he : e a = i := Fin.ext (val a)
      rw [← he, e.injective.extend_apply]
      simp [strFactor, val, a.isLt]
    · have off : i ∉ Set.range e := by
        rintro ⟨a, rfl⟩
        exact hi ((val a).symm ▸ a.isLt)
      rw [Function.extend_apply' _ _ _ off]
      simp [strFactor, hi]
  rw [strOp, eq, ← embed_tensor_str]
  have start : j ∈ bc.starts N k := by
    cases bc
    · exact Finset.mem_univ _
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [j] using h⟩
  exact Chain.embed_shift_mem_rangeLE h le_rfl start _

private theorem range_le_per {N k : ℕ} (bc : Boundary) :
    Chain.rangeLE (Fin 3) bc N k ≤ Chain.rangeLE (Fin 3) .periodic N k := by
  apply Submodule.span_mono
  rintro Q (hQ | ⟨m, h, hk, j, -, A, rfl⟩)
  · exact Or.inl hQ
  · exact Or.inr ⟨m, h, hk, j, Finset.mem_univ j, A, rfl⟩

private theorem str_exact {N k : ℕ} {D : Site} (hd : nonscalarOp D) (hk : 0 < k) (h : k ≤ N) :
    strOp D N k ∉ Chain.rangeLE (Fin 3) .periodic N (k - 1) := by
  classical
  let b := siteBasis (by decide : 0 < 3)
  let u : Letter 3 := .inl ()
  have hu : b u = 1 := siteBasis_unit _
  obtain ⟨a, ha, nz⟩ : ∃ a, a ≠ u ∧ b.repr D a ≠ 0 := by
    by_contra! vanish
    apply hd (b.repr D u)
    rw [← hu]
    apply b.repr.injective
    ext i
    by_cases hi : i = u
    · subst i; simp
    · simp [vanish i hi, hi]
  let w : Fin N → Letter 3 := fun i => if i.val < k then a else u
  have active (i : Fin k) : w (i.castLE h) ≠ u := by simp [w, i.isLt, ha]
  have outside : ¬ Within u w (k - 1) := by
    rintro (allId | ⟨j, fit⟩)
    · exact active ⟨0, hk⟩ (allId _)
    have fit' (i : Fin k) : ∃ t : Fin (k - 1), i.castLE h = Chain.offset j t.val := by
      obtain ⟨t, ht, eq⟩ := fit _ (active i)
      exact ⟨⟨t, ht⟩, eq⟩
    choose f hf using fit'
    have inj : Function.Injective f := by
      intro i l eq
      have same : i.castLE h = l.castLE h := by rw [hf i, eq, ← hf l]
      exact Fin.ext (congrArg (fun x : Fin N => x.val) same)
    have := Fintype.card_le_of_injective f inj
    simp only [Fintype.card_fin] at this
    omega
  intro low
  have zero := (mem_range_iff b hu _ _).mp low w outside
  rw [strOp, coeff_tensor] at zero
  apply (Finset.prod_ne_zero_iff.mpr ?_) zero
  intro i _
  by_cases hi : i.val < k
  · simpa only [strFactor, w, ite_eq_left hi] using nz
  · simp only [strFactor, w, ite_eq_right hi]
    rw [← hu]; simp

private theorem tensor_comm_str {N k : ℕ} {D : Site} (v : Fin N → Site)
    (hv : ∀ i, Commute (v i) D) :
    Commute (Op.tensor v) (strOp D N k) := by
  rw [Commute, SemiconjBy, strOp, Op.tensor_mul, Op.tensor_mul]
  congr 1
  funext i
  by_cases hi : i.val < k
  · simpa only [strFactor, ite_eq_left hi] using (hv i).eq
  · simp [strFactor, hi]

private theorem pair_comm_str {N k : ℕ} {A B D : Site}
    (hA : Commute A D) (hB : Commute B D) (e : Fin 2 ↪ Fin N) :
    Commute (Op.embed e (Op.tensor ![A, B])) (strOp D N k) := by
  rw [embed_tensor_str]
  apply tensor_comm_str
  intro i
  by_cases hi : i ∈ Set.range e
  · obtain ⟨j, rfl⟩ := hi
    rw [e.injective.extend_apply]
    fin_cases j
    · exact hA
    · exact hB
  · rw [Function.extend_apply' _ _ _ hi]
    exact Commute.one_left _

private theorem conserved_str {N k : ℕ} {D : Site} (bc : Boundary) (p : Parameters)
    (hv : Commute (potential p) D)
    (hb : ∀ e : Fin 2 ↪ Fin N, Commute (Op.embed e (bondDensity p)) (strOp D N k)) :
    Commute (hamiltonian bc p N) (strOp D N k) := by
  unfold hamiltonian
  apply Commute.add_left
  · split
    · exact Commute.sum_left _ _ _ fun _ _ => hb _
    · exact Commute.zero_left _
  · apply Commute.sum_left
    intro j _
    apply tensor_comm_str
    intro i
    by_cases hi : i = j
    · subst i; simpa only [Function.update_self] using hv
    · rw [Function.update_of_ne hi]; exact Commute.one_left _

private theorem applicable_spin1 (bc : Boundary) (p : Parameters) : Applicable (family bc p) :=
  ⟨show 2 ≤ 3 by decide,
    fun m => ⟨max (minimumSize bc) m, le_max_left (minimumSize bc) m, le_max_right (minimumSize bc) m⟩,
    fun N _ => hamiltonian_isHermitian bc p N,
    2, 0, fun N _ _ => hamiltonian_mem_rangeLE bc p N⟩

private theorem hierarchy_of_str {D : Site} (bc : Boundary) (p : Parameters)
    (hD : D.IsHermitian) (hd : nonscalarOp D)
    (comm : ∀ N k, Commute (hamiltonian bc p N) (strOp D N k)) :
    Satisfies (family bc p) := by
  classical
  have bound : EventualRangeBound (family bc p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE bc p N⟩
  have ex := (applicable_spin1 bc p).2.2.2
  have le := Nat.find_min' ex bound
  refine ⟨Nat.find ex, ⟨Nat.find_spec ex, fun _ h => Nat.find_min ex h⟩,
    fun a => a + 2, fun a => 2 * (a + 2), show Nat.find ex < 3 by omega,
    fun a _ => ⟨Nat.add_lt_add_right (Nat.lt_succ_self a) 2, le_rfl⟩, fun N _ => ?_⟩
  refine ⟨fun a => strOp D N (a.val + 2), fun a => ?_, fun a b => ?_⟩
  · have reached : 2 * (a.val + 2) ≤ N := a.property.2
    have fits : a.val + 2 ≤ N := by omega
    refine ⟨?_, ⟨str_mem bc fits (by omega), comm N _⟩,
      fun low => str_exact hd (show 0 < a.val + 2 by omega) fits (range_le_per bc low)⟩
    change (strOp D N (a.val + 2)).IsHermitian
    rw [Matrix.IsHermitian, strOp, Op.tensor_conjTranspose]
    congr 1; funext i; unfold strFactor; split <;> simp [hD.eq]
  · apply tensor_comm_str
    intro i; unfold strFactor; split
    · exact Commute.refl _
    · exact Commute.one_left _

/-! ### Diagonal projectors `proj0 = |+⟩⟨+|` and `proj2 = |-⟩⟨-|` -/

private noncomputable def proj0 : Site := Matrix.diagonal ![1, 0, 0]
private noncomputable def proj2 : Site := Matrix.diagonal ![0, 0, 1]

private theorem proj0_herm : proj0.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj0]

private theorem proj2_herm : proj2.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [proj2]

private theorem proj0_nonscalar : nonscalarOp proj0 := fun c hc => by
  have h0 := congrArg (fun M : Site => M 0 0) hc
  have h1 := congrArg (fun M : Site => M 1 1) hc
  simp [proj0] at h0 h1
  exact one_ne_zero (h0.trans h1.symm)

private theorem proj2_nonscalar : nonscalarOp proj2 := fun c hc => by
  have h0 := congrArg (fun M : Site => M 0 0) hc
  have h2 := congrArg (fun M : Site => M 2 2) hc
  simp [proj2] at h0 h2
  exact one_ne_zero (h2.trans h0.symm)

private theorem gen2_comm_diag (d : Fin 3 → ℂ) : Commute (generator 2) (Matrix.diagonal d) := by
  rw [Commute, SemiconjBy]
  change Spin.sz 2 * Matrix.diagonal d = Matrix.diagonal d * Spin.sz 2
  rw [Spin.sz, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
  congr 1; funext i; ring

private theorem gen4_comm_diag (d : Fin 3 → ℂ) : Commute (generator 4) (Matrix.diagonal d) := by
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [generator, Matrix.diagonal_mul, Matrix.mul_diagonal]; ring

private theorem diagonalPotential_comm_diag {p : Parameters} (hp : diagonalPotential p)
    (d : Fin 3 → ℂ) : Commute (potential p) (Matrix.diagonal d) := by
  rw [potential, Fin.sum_univ_eight]
  simp only [hp 0 (by decide) (by decide), hp 1 (by decide) (by decide),
    hp 3 (by decide) (by decide), hp 5 (by decide) (by decide),
    hp 6 (by decide) (by decide), hp 7 (by decide) (by decide),
    Complex.ofReal_zero, zero_smul, zero_add, add_zero]
  exact ((gen2_comm_diag d).smul_left _).add_left ((gen4_comm_diag d).smul_left _)

private theorem gen0_add_gen7_comm_proj2 : Commute (generator 0 + generator 7) proj2 := by
  rw [Commute, SemiconjBy]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [proj2, generator, Spin.sx, Spin.sz, Spin.lowering_apply, Spin.raising, Spin.Level,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem gen1_add_gen6_comm_proj2 : Commute (generator 1 + generator 6) proj2 := by
  rw [Commute, SemiconjBy]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [proj2, generator, Spin.sy, Spin.sz, Spin.lowering_apply, Spin.raising, Spin.Level,
      Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem gen0_sub_gen7_comm_proj0 : Commute (generator 0 - generator 7) proj0 := by
  rw [Commute, SemiconjBy]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [proj0, generator, Spin.sx, Spin.sz, Spin.lowering_apply, Spin.raising, Spin.Level,
      Matrix.mul_apply, Fin.sum_univ_three]

private theorem gen1_sub_gen6_comm_proj0 : Commute (generator 1 - generator 6) proj0 := by
  rw [Commute, SemiconjBy]
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [proj0, generator, Spin.sy, Spin.sz, Spin.lowering_apply, Spin.raising, Spin.Level,
      Matrix.mul_apply, Fin.sum_univ_three]

private theorem tensor_add_both (A B : Site) :
    Op.tensor ![A + B, A + B] =
      Op.tensor ![A, A] + Op.tensor ![A, B] + Op.tensor ![B, A] + Op.tensor ![B, B] := by
  ext s t
  simp only [Matrix.add_apply, Op.tensor_apply, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

private theorem tensor_sub_both (A B : Site) :
    Op.tensor ![A - B, A - B] =
      Op.tensor ![A, A] - Op.tensor ![A, B] - Op.tensor ![B, A] + Op.tensor ![B, B] := by
  ext s t
  simp only [Matrix.add_apply, Matrix.sub_apply, Op.tensor_apply, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  ring

/-! ### 1. `classicalDiagonal` -/

public theorem hierarchyClassicalDiagonal (bc : Boundary) :
    Claim (⟨Parameters, family bc⟩ : Model (ChainFamily bc))
      (LocalConservedQuantityHierarchy.criterion bc) classicalDiagonal := by
  refine ⟨⟨⟨0, 0⟩, fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun p _ => applicable_spin1 bc p, fun p hp => ?_⟩
  refine hierarchy_of_str bc p proj0_herm proj0_nonscalar fun N k =>
    conserved_str bc p (diagonalPotential_comm_diag hp.2 _) fun e => ?_
  unfold bondDensity
  simp only [Op.embed_sum, Op.embed_smul]
  refine Commute.sum_left _ _ _ fun a _ => Commute.sum_left _ _ _ fun b _ => ?_
  by_cases hab : (a = 2 ∨ a = 4) ∧ (b = 2 ∨ b = 4)
  · apply Commute.smul_left
    have ha : Commute (generator a) proj0 := by
      rcases hab.1 with rfl | rfl
      · exact gen2_comm_diag _
      · exact gen4_comm_diag _
    have hb : Commute (generator b) proj0 := by
      rcases hab.2 with rfl | rfl
      · exact gen2_comm_diag _
      · exact gen4_comm_diag _
    exact pair_comm_str ha hb e
  · simp [hp.1 a b hab, Commute.zero_left]

/-! ### 2. `minimalMotzkinI` -/

private theorem bond_minimalMotzkinI {p : Parameters} (hp : minimalMotzkinI p) :
    bondDensity p =
      ((-1 / 4 : ℝ) : ℂ) • Op.tensor ![generator 0 + generator 7, generator 0 + generator 7] +
      ((-1 / 4 : ℝ) : ℂ) • Op.tensor ![generator 1 + generator 6, generator 1 + generator 6] +
      ((-1 / 6 : ℝ) : ℂ) • Op.tensor ![generator 2, generator 4] +
      ((-1 / 6 : ℝ) : ℂ) • Op.tensor ![generator 4, generator 2] +
      ((-1 / 9 : ℝ) : ℂ) • Op.tensor ![generator 4, generator 4] := by
  rw [bondDensity, hp.1, tensor_add_both, tensor_add_both]
  simp only [Fin.sum_univ_eight, realBlocks, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_zero, zero_smul, zero_add, add_zero,
    smul_add]
  norm_num
  abel

public theorem hierarchyMinimalMotzkinI (bc : Boundary) :
    Claim (⟨Parameters, family bc⟩ : Model (ChainFamily bc))
      (LocalConservedQuantityHierarchy.criterion bc) minimalMotzkinI := by
  have hex : ∃ p, minimalMotzkinI p :=
    ⟨⟨realBlocks (-1 / 4) (-1 / 4) (-1 / 4) (-1 / 4) 0 0 (-1 / 6) (-1 / 6) (-1 / 9),
      diagonalField (1 / 3) (-1 / 9)⟩, rfl, rfl⟩
  refine ⟨hex, fun p _ => applicable_spin1 bc p, fun p hp => ?_⟩
  have hdp : diagonalPotential p := by
    intro i h2 h4; rw [hp.2]; fin_cases i <;> simp_all [diagonalField]
  refine hierarchy_of_str bc p proj2_herm proj2_nonscalar fun N k =>
    conserved_str bc p (diagonalPotential_comm_diag hdp _) fun e => ?_
  rw [bond_minimalMotzkinI hp]
  simp only [Op.embed_add, Op.embed_smul]
  exact (((((pair_comm_str gen0_add_gen7_comm_proj2 gen0_add_gen7_comm_proj2 e).smul_left _).add_left
    ((pair_comm_str gen1_add_gen6_comm_proj2 gen1_add_gen6_comm_proj2 e).smul_left _)).add_left
    ((pair_comm_str (gen2_comm_diag _) (gen4_comm_diag _) e).smul_left _)).add_left
    ((pair_comm_str (gen4_comm_diag _) (gen2_comm_diag _) e).smul_left _)).add_left
    ((pair_comm_str (gen4_comm_diag _) (gen4_comm_diag _) e).smul_left _)

/-! ### 3. `minimalMotzkinII` -/

private theorem bond_minimalMotzkinII {p : Parameters} (hp : minimalMotzkinII p) :
    bondDensity p =
      ((-1 / 4 : ℝ) : ℂ) • Op.tensor ![generator 0 - generator 7, generator 0 - generator 7] +
      ((-1 / 4 : ℝ) : ℂ) • Op.tensor ![generator 1 - generator 6, generator 1 - generator 6] +
      ((1 / 6 : ℝ) : ℂ) • Op.tensor ![generator 2, generator 4] +
      ((1 / 6 : ℝ) : ℂ) • Op.tensor ![generator 4, generator 2] +
      ((-1 / 9 : ℝ) : ℂ) • Op.tensor ![generator 4, generator 4] := by
  rw [bondDensity, hp.1, tensor_sub_both, tensor_sub_both]
  simp only [Fin.sum_univ_eight, realBlocks, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four,
    Matrix.head_cons, Matrix.tail_cons, Complex.ofReal_zero, zero_smul, zero_add, add_zero,
    smul_add, smul_sub]
  norm_num
  abel

public theorem hierarchyMinimalMotzkinII (bc : Boundary) :
    Claim (⟨Parameters, family bc⟩ : Model (ChainFamily bc))
      (LocalConservedQuantityHierarchy.criterion bc) minimalMotzkinII := by
  have hex : ∃ p, minimalMotzkinII p :=
    ⟨⟨realBlocks (-1 / 4) (-1 / 4) (1 / 4) (1 / 4) 0 0 (1 / 6) (1 / 6) (-1 / 9),
      diagonalField (-1 / 3) (-1 / 9)⟩, rfl, rfl⟩
  refine ⟨hex, fun p _ => applicable_spin1 bc p, fun p hp => ?_⟩
  have hdp : diagonalPotential p := by
    intro i h2 h4; rw [hp.2]; fin_cases i <;> simp_all [diagonalField]
  refine hierarchy_of_str bc p proj0_herm proj0_nonscalar fun N k =>
    conserved_str bc p (diagonalPotential_comm_diag hdp _) fun e => ?_
  rw [bond_minimalMotzkinII hp]
  simp only [Op.embed_add, Op.embed_smul]
  exact (((((pair_comm_str gen0_sub_gen7_comm_proj0 gen0_sub_gen7_comm_proj0 e).smul_left _).add_left
    ((pair_comm_str gen1_sub_gen6_comm_proj0 gen1_sub_gen6_comm_proj0 e).smul_left _)).add_left
    ((pair_comm_str (gen2_comm_diag _) (gen4_comm_diag _) e).smul_left _)).add_left
    ((pair_comm_str (gen4_comm_diag _) (gen2_comm_diag _) e).smul_left _)).add_left
    ((pair_comm_str (gen4_comm_diag _) (gen4_comm_diag _) e).smul_left _)

/-! ### Exported targets (6) -/

public theorem periodicClassicalDiagonal :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.classicalDiagonal :=
  hierarchyClassicalDiagonal .periodic

public theorem openFreeClassicalDiagonal :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.openFree.classicalDiagonal :=
  hierarchyClassicalDiagonal .openFree

public theorem periodicMinimalMotzkinI :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.minimalMotzkinI :=
  hierarchyMinimalMotzkinI .periodic

public theorem openFreeMinimalMotzkinI :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.openFree.minimalMotzkinI :=
  hierarchyMinimalMotzkinI .openFree

public theorem periodicMinimalMotzkinII :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.periodic.minimalMotzkinII :=
  hierarchyMinimalMotzkinII .periodic

public theorem openFreeMinimalMotzkinII :
    Tasks.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.openFree.minimalMotzkinII :=
  hierarchyMinimalMotzkinII .openFree

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
