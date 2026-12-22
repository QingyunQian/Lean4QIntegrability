module

public import Lean4QIntegrability.Core.Lattice.Locality
public import Lean4QIntegrability.Core.Lattice.Tensor
public import Mathlib.Algebra.Lie.OfAssociative
import Mathlib.Data.Matrix.Basis

/-! # Locality of commutators on chains and rings

Only pairs of overlapping blocks contribute. In each such pair the
earlier block starts an interval containing their union, even across
the periodic seam. -/

@[expose] public section

namespace Lean4QIntegrability

variable {B : Type*} [DecidableEq B]

namespace Op

variable {ι κ μ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype μ]

private theorem single_tensor (s t : κ → B) (z : ℂ) :
    Matrix.single s t z = z • tensor (fun i => Matrix.single (s i) (t i) 1) := by
  classical
  ext x y
  by_cases h : s = x ∧ t = y
  · rcases h with ⟨rfl, rfl⟩
    simp
  rw [Matrix.single_apply_of_ne _ _ _ _ _ h, Matrix.smul_apply, tensor_apply]
  have bad : ∃ i, ¬ (s i = x i ∧ t i = y i) := by
    by_contra! e
    exact h ⟨funext fun i => (e i).1, funext fun i => (e i).2⟩
  obtain ⟨i, hi⟩ := bad
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by
    exact Matrix.single_apply_of_ne _ _ _ _ _ hi), smul_zero]

/-- Operators on disjoint sets of sites commute for arbitrary block
matrices, including sums of tensor products. -/
theorem embed_commute_of_disjoint [Fintype B] (e : κ ↪ ι) (f : μ ↪ ι)
    (disjoint : ∀ a c, e a ≠ f c) (A : Op B κ) (C : Op B μ) :
    Commute (embed e A) (embed f C) := by
  induction A using Matrix.induction_on' with
  | h_zero => rw [embed_zero]; exact Commute.zero_left _
  | h_add _ _ ha hb => rw [embed_add]; exact ha.add_left hb
  | h_std_basis s t z =>
    induction C using Matrix.induction_on' with
    | h_zero => rw [embed_zero]; exact Commute.zero_right _
    | h_add _ _ ha hb => rw [embed_add]; exact ha.add_right hb
    | h_std_basis x y w =>
      rw [single_tensor, single_tensor, embed_smul, embed_smul]
      exact ((embed_tensor_commute e f _ _ fun a c h =>
        (disjoint a c h).elim).smul_left z).smul_right w

end Op

namespace Chain

variable {b : Boundary} {L k r m n : ℕ}

/-- The local filtration is closed under adjoints for either boundary. -/
theorem conjTranspose_mem_rangeLE {A : Op B (Fin L)} (p : A ∈ rangeLE B b L k) :
    A.conjTranspose ∈ rangeLE B b L k := by
  induction p using Submodule.span_induction with
  | mem _ h =>
    rcases h with rfl | ⟨m, hm, hk, j, hj, A, rfl⟩
    · rw [Matrix.conjTranspose_one]; exact one_mem_rangeLE
    rw [Op.embed_conjTranspose]
    exact embed_shift_mem_rangeLE hm hk hj _
  | zero => simp
  | add _ _ _ _ ha hb => rw [Matrix.conjTranspose_add]; exact Submodule.add_mem _ ha hb
  | smul z _ _ ha => rw [Matrix.conjTranspose_smul]; exact Submodule.smul_mem _ _ ha

/-- Once the whole chain fits, every operator is local. For the empty
chain the identity alone spans the full matrix space. -/
theorem rangeLE_top (full : L ≤ k) : rangeLE B b L k = ⊤ := by
  apply top_unique
  intro A _
  by_cases h : 0 < L
  · let i : Fin L := ⟨0, h⟩
    have start : i ∈ b.starts L L := by cases b <;> simp [Boundary.starts, i]
    have hi (j : Fin L) : shift i le_rfl j = j :=
      Fin.ext (by simp [i, Nat.mod_eq_of_lt j.isLt])
    have he : Op.embed (shift i le_rfl) A = A := by
      ext s t
      rw [Op.embed_apply, ite_eq_left (fun j hj => absurd (hi j) (hj j))]
      have eq (z : Fin L → B) : z ∘ shift i le_rfl = z :=
        funext fun j => congrArg z (hi j)
      rw [eq, eq]
    exact he ▸ embed_shift_mem_rangeLE le_rfl full start A
  obtain rfl : L = 0 := by omega
  let x : Fin 0 → B := Fin.elim0
  have e : A = A x x • (1 : Op B (Fin 0)) := by
    ext s t
    rw [Subsingleton.elim s x, Subsingleton.elim t x]
    simp
  rw [e]
  exact Submodule.smul_mem _ _ one_mem_rangeLE

private theorem offset_sum (i : Fin L) (s t : ℕ) :
    offset (offset i s) t = offset i (s + t) := by
  apply Fin.ext
  simp [Nat.add_assoc]

private theorem offset_self (i : Fin L) : offset i 0 = i := by
  apply Fin.ext
  simp [Nat.mod_eq_of_lt i.isLt]

private theorem overlap_start {i j : Fin L} {a c : ℕ}
    (meet : offset i a = offset j c) (le : c ≤ a) (small : c ≤ L) :
    offset i (a - c) = j := by
  have back (x : Fin L) : offset (offset x c) (L - c) = x := by
    rw [offset_sum, Nat.add_sub_of_le small]
    apply Fin.ext
    simp [Nat.mod_eq_of_lt x.isLt]
  rw [← back (offset i (a - c)), offset_sum i (a - c) c, Nat.sub_add_cancel le, meet, back]

/-- Place a subinterval operator inside a larger block, then embed that
block at its original position. -/
private theorem embed_inside (i : Fin L) {t d : ℕ} (ht : t ≤ L) (hm : m ≤ L)
    (fits : d + m ≤ t) (A : Op B (Fin m)) :
    ∃ C : Op B (Fin t), Op.embed (shift i ht) C = Op.embed (shift (offset i d) hm) A := by
  let e : Fin m ↪ Fin t :=
    ⟨fun a => ⟨d + a.val, by omega⟩,
      fun a c h => Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))⟩
  have same : e.trans (shift i ht) = shift (offset i d) hm := by
    ext a
    exact congrArg Fin.val (offset_sum i d a.val).symm
  exact ⟨Op.embed e A, by rw [Op.embed_embed, same]⟩

variable [Fintype B]

private theorem lie_overlap (hm : m ≤ L) (hn : n ≤ L) (large : m + n - 1 ≤ L)
    {i j : Fin L} (hi : i ∈ b.starts L m) (hj : j ∈ b.starts L n)
    {a : Fin m} {c : Fin n} (meet : shift i hm a = shift j hn c) (le : c.val ≤ a.val)
    (A : Op B (Fin m)) (C : Op B (Fin n)) :
    ⁅Op.embed (shift i hm) A, Op.embed (shift j hn) C⁆ ∈ rangeLE B b L (m + n - 1) := by
  let d := a.val - c.val
  have start : offset i d = j := overlap_start meet le (by omega)
  let t := max m (d + n)
  have dt : d + n ≤ t := le_max_right _ _
  have mt : m ≤ t := le_max_left _ _
  have bound : t ≤ m + n - 1 := by unfold t d; omega
  have ht := bound.trans large
  have ok : i ∈ b.starts L t := by
    cases b
    · exact Finset.mem_univ _
    simp only [Boundary.starts, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj ⊢
    have val : j.val = i.val + d := by
      rw [← start, offset_val, Nat.mod_eq_of_lt (by unfold d; omega)]
    unfold t
    omega
  obtain ⟨A', eA⟩ := embed_inside i ht hm (d := 0) (by omega) A
  obtain ⟨C', eC⟩ := embed_inside i ht hn dt C
  rw [offset_self] at eA
  rw [start] at eC
  rw [← eA, ← eC, Ring.lie_def, ← Op.embed_mul, ← Op.embed_mul, ← Op.embed_sub]
  exact embed_shift_mem_rangeLE ht bound ok _

private theorem lie_blocks (hm : m ≤ L) (hn : n ≤ L) (large : m + n - 1 ≤ L)
    {i j : Fin L} (hi : i ∈ b.starts L m) (hj : j ∈ b.starts L n)
    (A : Op B (Fin m)) (C : Op B (Fin n)) :
    ⁅Op.embed (shift i hm) A, Op.embed (shift j hn) C⁆ ∈ rangeLE B b L (m + n - 1) := by
  by_cases hd : ∀ a c, shift i hm a ≠ shift j hn c
  · rw [(Op.embed_commute_of_disjoint _ _ hd A C).lie_eq]
    exact Submodule.zero_mem _
  push Not at hd
  obtain ⟨a, c, meet⟩ := hd
  rcases le_total c.val a.val with le | le
  · exact lie_overlap hm hn large hi hj meet le A C
  rw [Ring.lie_def, ← neg_sub, Nat.add_comm m n]
  exact Submodule.neg_mem _ (lie_overlap hn hm (by omega) hj hi meet.symm le C A)

variable {P Q : Op B (Fin L)}

/-- The commutator of a k-local and an r-local operator is at most
(k+r−1)-local. The formula with natural subtraction also covers zero
range, and a range at least the chain length covers every operator. -/
theorem lie_mem_rangeLE (p : P ∈ rangeLE B b L k) (q : Q ∈ rangeLE B b L r) :
    ⁅P, Q⁆ ∈ rangeLE B b L (k + r - 1) := by
  by_cases full : L ≤ k + r - 1
  · rw [rangeLE_top full]
    exact Submodule.mem_top
  induction p using Submodule.span_induction with
  | mem _ hp =>
    rcases hp with rfl | ⟨m, hm, mk, i, hi, A, rfl⟩
    · simp [Ring.lie_def]
    induction q using Submodule.span_induction with
    | mem _ hq =>
      rcases hq with rfl | ⟨n, hn, nr, j, hj, C, rfl⟩
      · simp [Ring.lie_def]
      exact rangeLE_mono (by omega : m + n - 1 ≤ k + r - 1)
        (lie_blocks hm hn (by omega) hi hj A C)
    | zero => simp [Ring.lie_def]
    | add _ _ _ _ h₁ h₂ =>
      rw [Ring.lie_def, mul_add, add_mul, add_sub_add_comm]
      exact Submodule.add_mem _ h₁ h₂
    | smul z _ _ h =>
      rw [Ring.lie_def, Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
      exact Submodule.smul_mem _ z h
  | zero => simp [Ring.lie_def]
  | add _ _ _ _ h₁ h₂ =>
    rw [Ring.lie_def, add_mul, mul_add, add_sub_add_comm]
    exact Submodule.add_mem _ h₁ h₂
  | smul z _ _ h =>
    rw [Ring.lie_def, Matrix.smul_mul, Matrix.mul_smul, ← smul_sub]
    exact Submodule.smul_mem _ z h

end Chain
end Lean4QIntegrability
