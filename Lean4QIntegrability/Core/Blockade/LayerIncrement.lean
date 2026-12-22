module

public import Lean4QIntegrability.Core.Blockade.LayerCut
public import Lean4QIntegrability.Core.Blockade.Nearby
public import Lean4QIntegrability.Core.Matrix.SplitIncrement

/-! # Changes of the second moment after deleting an arbitrary set of sites -/

@[expose] public section

namespace Lean4QIntegrability.Blockade.Tiling
noncomputable section

open MatrixPath Physical

variable {L : ℕ} {t : ℝ}

def pairSquare (s r : Finset (Fin L)) (t : ℝ) (ht : 0 ≤ t) : ℝ :=
  hsSquared (transportedLog (∑ i ∈ s, flip .periodic i)
    (∑ j ∈ r, flip .periodic j) t ht)

theorem pairSquare_comm (s r : Finset (Fin L)) (t : ℝ) (ht : 0 ≤ t) :
    pairSquare s r t ht = pairSquare r s t ht := by
  rw [pairSquare, pairSquare, transportedLog_swap (sum_hermitian _) (sum_hermitian _)]

/-- Adding a collection of gates to one sublattice costs at most
four times its cardinality in the total second moment. The other
sublattice may already be completely populated. -/
theorem pairSquare_increment (hL : Even L) {s r c : Finset (Fin L)}
    (sc : Disjoint s c) (rc : Disjoint r c)
    (same : ∀ i ∈ s, ∀ j ∈ c, Even i.val ↔ Even j.val)
    (mono : ∀ i ∈ r, ∀ j ∈ r, Even i.val ↔ Even j.val) (ht : 0 < t) :
    0 ≤ pairSquare (s ∪ c) r t ht.le - pairSquare s r t ht.le ∧
    pairSquare (s ∪ c) r t ht.le - pairSquare s r t ht.le ≤ 4 * c.card := by
  let d := nearby r c
  let b := r \ d
  have sub : d ⊆ r := nearby_subset r c
  have small : b ⊆ r := Finset.sdiff_subset
  have commute := commute_flips_of_parity hL b d
    (fun i hi j hj => mono i (small hi) j (sub hj))
  have joined : (∑ i ∈ b, flip .periodic i) + ∑ j ∈ d, flip .periodic j =
      ∑ i ∈ r, flip .periodic i := Finset.sum_sdiff sub
  have full := trace_log_splitPositive_mul_flips sc rc t
  have h := transportedLog_increment_bounds (sum_hermitian s) (sum_hermitian b)
    (sum_hermitian c) (sum_hermitian d) ht (commute_flips_of_parity hL s c same)
    (commute_sdiff_nearby r c) commute
    (trace_log_splitPositive_mul_flips sc (Disjoint.mono_left small rc) t)
    (by rw [joined]; exact full)
  rw [joined, ← Finset.sum_union sc] at h
  refine ⟨(hsSquared_nonneg _).trans h.1, h.2.trans ?_⟩
  have size : (d.card : ℝ) ≤ 2 * (c.card : ℝ) := by exact_mod_cast card_nearby_le r c
  linarith only [size, hsSquared_sum_flips_le c, hsSquared_sum_flips_le d]

/-- Every site omitted from either sublattice decreases the second
moment. Each one costs at most four, even across the closing bond. -/
theorem layerNorm_sq_sub (hL : Even L) (s : Finset (Fin L)) (ht : 0 < t) :
    0 ≤ layerNorm (L := L) Finset.univ t ht.le ^ 2 - layerNorm s t ht.le ^ 2 ∧
    layerNorm (L := L) Finset.univ t ht.le ^ 2 - layerNorm s t ht.le ^ 2 ≤
      4 * ((Finset.univ \ s).card : ℝ) := by
  let e (u : Finset (Fin L)) := u.filter fun i => Even i.val
  let o (u : Finset (Fin L)) := u.filter fun i => ¬ Even i.val
  let c := Finset.univ \ s
  have together : s ∪ c = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
  have et : e s ∪ e c = e Finset.univ := by unfold e; rw [← Finset.filter_union, together]
  have ot : o s ∪ o c = o Finset.univ := by unfold o; rw [← Finset.filter_union, together]
  have ee : Disjoint (e s) (e c) :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 (Finset.mem_filter.mp hi).1
  have oo : Disjoint (o s) (o c) :=
    Finset.disjoint_left.mpr fun _ hi hj =>
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp hj).1).2 (Finset.mem_filter.mp hi).1
  have away (u v : Finset (Fin L)) : Disjoint (o u) (e v) :=
    Finset.disjoint_left.mpr fun _ hi hj => (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  have first := pairSquare_increment hL ee (away s c)
    (fun _ hi _ hj => iff_of_true (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    (fun _ hi _ hj => iff_of_false (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2) ht
  have second := pairSquare_increment hL oo (away c Finset.univ).symm
    (fun _ hi _ hj => iff_of_false (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2)
    (fun _ hi _ hj => iff_of_true (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2) ht
  rw [et] at first
  rw [ot, pairSquare_comm (o Finset.univ), pairSquare_comm (o s)] at second
  have eq (u : Finset (Fin L)) : layerNorm u t ht.le ^ 2 = pairSquare (e u) (o u) t ht.le :=
    Real.sq_sqrt (hsSquared_nonneg _)
  have card : (↑(e c).card : ℝ) + ↑(o c).card = c.card := by
    rw [← Nat.cast_add, show (e c).card + (o c).card = c.card from
      Finset.card_filter_add_card_filter_not (s := c) (fun i => Even i.val)]
  rw [eq, eq, ← show (↑(e c).card : ℝ) + ↑(o c).card = (Finset.univ \ s).card from card]
  constructor <;> linarith only [first.1, first.2, second.1, second.2]

end
end Lean4QIntegrability.Blockade.Tiling
