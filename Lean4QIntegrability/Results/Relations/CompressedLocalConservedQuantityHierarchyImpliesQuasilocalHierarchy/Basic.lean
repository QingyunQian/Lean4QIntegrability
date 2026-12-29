module

public import Lean4QIntegrability.Tasks.Relations.CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy
import Mathlib.Data.Finset.Max
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.NormNum

namespace Lean4QIntegrability.Results.Relations.CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy

/-- A real linear combination of Hermitian matrices is Hermitian. -/
private theorem isHermitian_real_span {ι : Type*}
    {S : Set (Matrix ι ι ℂ)} (hS : ∀ A ∈ S, A.IsHermitian)
    {A : Matrix ι ι ℂ} (hA : A ∈ Submodule.span ℝ S) : A.IsHermitian := by
  induction hA using Submodule.span_induction with
  | mem x hx => exact hS x hx
  | zero => exact Matrix.isHermitian_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul r x _ hx =>
      rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hx.eq]
      simp

/-- Commutation extends bilinearly from a generating set to its real linear span. -/
private theorem commute_real_span {ι : Type*} [Fintype ι]
    {S : Set (Matrix ι ι ℂ)} (hS : ∀ A ∈ S, ∀ B ∈ S, Commute A B)
    {A B : Matrix ι ι ℂ} (hA : A ∈ Submodule.span ℝ S) (hB : B ∈ Submodule.span ℝ S) :
    Commute A B := by
  induction hA using Submodule.span_induction with
  | mem x hx =>
      induction hB using Submodule.span_induction with
      | mem y hy => exact hS x hx y hy
      | zero => exact Commute.zero_right _
      | add y z _ _ hy hz => exact hy.add_right hz
      | smul r y _ hy => exact hy.smul_right r
  | zero => exact Commute.zero_left _
  | add x y _ _ hx hy => exact hx.add_left hy
  | smul r x _ hx => exact hx.smul_left r

private theorem strictMono_step {r : ℕ} {range : ℕ → ℕ}
    (h1 : r < range 1) (hstep : ∀ a : ℕ, 1 ≤ a → range a < range (a + 1)) :
    ∀ m : ℕ, (if m = 0 then r else range m) < range (m + 1)
  | 0 => by simpa using h1
  | m + 1 => by simpa using hstep (m + 1) (Nat.succ_pos m)

/-- On a periodic physical chain, every family with a commuting compressed local
conserved-quantity hierarchy also satisfies `QuasilocalHierarchy`. For each requested
number `n ≥ 1` of extra directions, the real span of `1, H, Q₁, …, Qₙ` has dimension at
least `n + finrank (span {1, H})` by strict monotonicity of the exact compressed ranges,
and every element lies in `localSpace (range n)`, giving an exact compressed approximant
for `k ≥ range n` and a scalar trace approximant for `k < range n`. -/
public theorem periodic :
    Tasks.Relations.CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy.periodic := by
  classical
  rintro H - ⟨hdim, hunb, hne, hherm, _⟩
    ⟨r, hr, range, threshold, hfirst, hstep, hhier⟩
  refine ⟨⟨hunb, hherm, hdim, hne⟩, ?_⟩
  intro n hn
  refine ⟨(2 : ℝ) ^ (range n), 1 / 2, by positivity, by norm_num, by norm_num, ?_⟩
  obtain ⟨M, hM⟩ := hr.1
  let B : ℕ := max M ((Finset.Icc 1 n).sup threshold)
  refine ⟨B, fun L hL hBL => ?_⟩
  obtain ⟨Q, hQprop, hQcomm⟩ := hhier L hL
  have hML : M ≤ L := (le_max_left _ _).trans hBL
  have hHmem : H.hamiltonian L hL ∈ H.localSpace L hL r := hM L hL hML
  have hthr : ∀ a : ℕ, 1 ≤ a → a ≤ n → threshold a ≤ L := fun a ha1 han =>
    (Finset.le_sup (f := threshold) (Finset.mem_Icc.mpr ⟨ha1, han⟩)).trans
      ((le_max_right _ _).trans hBL)
  let qa : (a : ℕ) → 1 ≤ a → a ≤ n →
      CompressedLocalConservedQuantityHierarchy.Available threshold L :=
    fun a ha1 han => ⟨a, ha1, hthr a ha1 han⟩
  -- Build the nested real subspaces `V m = span ℝ ({1, H} ∪ {Q₁, …, Qₘ})` for `m ≤ n`.
  let base : Submodule ℝ (H.Phys L hL) := Submodule.span ℝ {1, H.hamiltonian L hL}
  let gens : ℕ → Set (H.Phys L hL) := fun m =>
    {1, H.hamiltonian L hL} ∪ {X | ∃ (a : ℕ) (ha1 : 1 ≤ a) (ham : a ≤ m) (han : a ≤ n),
      X = Q (qa a ha1 han)}
  let V : ℕ → Submodule ℝ (H.Phys L hL) := fun m => Submodule.span ℝ (gens m)
  let rseq : ℕ → ℕ := fun m => if m = 0 then r else range m
  have hr_step : ∀ m : ℕ, rseq m < range (m + 1) :=
    strictMono_step hfirst (fun a ha => (hstep a ha).1)
  have hr_mono : Monotone rseq := by
    refine monotone_nat_of_le_succ fun m => ?_
    change rseq m ≤ range (m + 1)
    exact le_of_lt (hr_step m)
  have hV_local : ∀ m ≤ n, V m ≤ (H.localSpace L hL (rseq m)).restrictScalars ℝ := by
    intro m hm
    rw [Submodule.span_le]
    rintro X (hX | ⟨a, ha1, ham, han, rfl⟩)
    · rcases hX with rfl | rfl
      · exact H.one_mem_localSpace L hL (rseq m)
      · exact H.localSpace_mono L hL (hr_mono (Nat.zero_le m)) hHmem
    · have ha_le : rseq a ≤ rseq m := hr_mono ham
      have hqa : Q (qa a ha1 han) ∈ H.localSpace L hL (range a) := (hQprop (qa a ha1 han)).2.1.2.1
      have hrseq_a : rseq a = range a := by simp [rseq, Nat.ne_of_gt ha1]
      rw [← hrseq_a] at hqa
      exact H.localSpace_mono L hL ha_le hqa
  have hV_mono : ∀ m, V m ≤ V (m + 1) := fun m => by
    apply Submodule.span_mono
    rintro X (hX | ⟨a, ha1, ham, han, rfl⟩)
    · exact Or.inl hX
    · exact Or.inr ⟨a, ha1, ham.trans (Nat.le_succ m), han, rfl⟩
  have hdim_step : ∀ m, m ≤ n → m + Module.finrank ℝ base ≤ Module.finrank ℝ (V m) := by
    intro m
    induction m with
    | zero =>
        intro _
        have hV0 : V 0 = base := by
          apply congrArg (Submodule.span ℝ)
          ext X
          constructor
          · rintro (hX | ⟨a, ha1, ha0, -⟩)
            · exact hX
            · omega
          · exact Or.inl
        rw [zero_add, hV0]
    | succ m ih =>
        intro hm1
        have hm : m ≤ n := Nat.le_of_succ_le hm1
        have hlt : V m < V (m + 1) := by
          refine lt_of_le_of_ne (hV_mono m) fun heq => ?_
          have hmem_succ : Q (qa (m + 1) (Nat.succ_pos m) hm1) ∈ V (m + 1) :=
            Submodule.subset_span (Or.inr ⟨m + 1, Nat.succ_pos m, le_rfl, hm1, rfl⟩)
          rw [← heq] at hmem_succ
          have hin_rm : Q (qa (m + 1) (Nat.succ_pos m) hm1) ∈ H.localSpace L hL (rseq m) :=
            hV_local m hm hmem_succ
          have hin_prev : Q (qa (m + 1) (Nat.succ_pos m) hm1) ∈ H.localSpace L hL (range (m + 1) - 1) :=
            H.localSpace_mono L hL (Nat.le_sub_one_of_lt (hr_step m)) hin_rm
          exact (hQprop (qa (m + 1) (Nat.succ_pos m) hm1)).2.1.2.2 hin_prev
        have hgens_fin : (gens (m + 1)).Finite := by
          refine (Set.toFinite {1, H.hamiltonian L hL}).union ?_
          refine ((Finset.Icc 1 (m + 1)).finite_toSet.image fun a =>
            if h : 1 ≤ a ∧ a ≤ n then Q (qa a h.1 h.2) else 0).subset ?_
          rintro X ⟨a, ha1, ham, han, rfl⟩
          exact ⟨a, Finset.mem_Icc.mpr ⟨ha1, ham⟩, by simp [ha1, han]⟩
        have : FiniteDimensional ℝ (V (m + 1)) :=
          FiniteDimensional.span_of_finite ℝ hgens_fin
        have hfin_lt : Module.finrank ℝ (V m) < Module.finrank ℝ (V (m + 1)) :=
          Submodule.finrank_lt_finrank_of_lt hlt
        have hprev := ih hm
        omega
  refine ⟨V n, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Hermiticity on `V n`
    intro A hA
    refine isHermitian_real_span ?_ hA
    rintro X (hX | ⟨a, ha1, _, han, rfl⟩)
    · rcases hX with rfl | rfl
      · exact Matrix.isHermitian_one
      · exact hherm L hL
    · exact (hQprop (qa a ha1 han)).1
  · -- `1 ∈ V n`
    exact Submodule.subset_span (Or.inl (Set.mem_insert _ _))
  · -- `H ∈ V n`
    exact Submodule.subset_span (Or.inl (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
  · -- `n + finrank ℝ (span {1, H}) ≤ finrank ℝ (V n)`
    exact hdim_step n le_rfl
  · -- Mutual commutativity on `V n`
    intro A hA F hF
    refine commute_real_span ?_ hA hF
    rintro X (hX | ⟨a, ha1, _, han, rfl⟩) Y (hY | ⟨b, hb1, _, hbn, rfl⟩)
    · rcases hX with rfl | rfl <;> rcases hY with rfl | rfl
      · exact Commute.refl _
      · exact Commute.one_left _
      · exact Commute.one_right _
      · exact Commute.refl _
    · rcases hX with rfl | rfl
      · exact Commute.one_left _
      · exact (hQprop (qa b hb1 hbn)).2.2
    · rcases hY with rfl | rfl
      · exact Commute.one_right _
      · exact (hQprop (qa a ha1 han)).2.2.symm
    · exact hQcomm (qa a ha1 han) (qa b hb1 hbn)
  · -- Exponential approximation on `V n`
    intro A hA k
    have hA_loc : A ∈ H.localSpace L hL (range n) := by
      have h := hV_local n le_rfl hA
      simpa [rseq, Nat.ne_of_gt hn] using h
    by_cases hk : range n ≤ k
    · refine ⟨A, H.localSpace_mono L hL hk hA_loc, ?_⟩
      rw [sub_self]
      have h0 : Physical.hsSquared (0 : H.Phys L hL) = 0 := by
        simp [Physical.hsSquared, Physical.normalizedTrace]
      rw [h0]
      exact mul_nonneg (by positivity) (Physical.hsSquared_nonneg _)
    · have hlt : k < range n := Nat.lt_of_not_ge hk
      refine ⟨Physical.normalizedTrace A • (1 : H.Phys L hL),
        Submodule.smul_mem _ _ (H.one_mem_localSpace L hL k), ?_⟩
      change Physical.hsSquared (Physical.centered A) ≤
        (2 : ℝ) ^ range n * (1 / 2 : ℝ) ^ k * Physical.hsSquared (Physical.centered A)
      have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ range n * (1 / 2 : ℝ) ^ k := by
        have hpow : (2 : ℝ) ^ k ≤ (2 : ℝ) ^ range n := by
          exact pow_le_pow_right₀ (by norm_num) (le_of_lt hlt)
        have hpos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
        rw [one_div, inv_pow, ← div_eq_mul_inv, one_le_div hpos]
        exact hpow
      calc
        Physical.hsSquared (Physical.centered A)
            = 1 * Physical.hsSquared (Physical.centered A) := (one_mul _).symm
        _ ≤ (2 : ℝ) ^ range n * (1 / 2 : ℝ) ^ k * Physical.hsSquared (Physical.centered A) :=
            mul_le_mul_of_nonneg_right h1 (Physical.hsSquared_nonneg _)

end Lean4QIntegrability.Results.Relations.CompressedLocalConservedQuantityHierarchyImpliesQuasilocalHierarchy
