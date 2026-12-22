module

public import Lean4QIntegrability.Core.Blockade.Symmetry
public import Mathlib.Data.Nat.Fib.Basic
import Lean4QIntegrability.Core.Blockade.WordCoeff
import Mathlib.Data.Fin.Tuple.Basic

/-! # Periodic blockade state counts

Cut the ring at a prescribed site and count words with fixed endpoint
bits. The occupied endpoint count also gives the number of legal
flips in either direction at that site. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade

variable {L : ℕ}

/-- Number of legal states of the periodic chain. -/
def periodicCount (L : ℕ) : ℕ := Fintype.card (Basis .periodic L)

/-- Number of legal states with an excitation at a prescribed site. -/
def occupiedCount (i : Fin L) : ℕ :=
  Fintype.card {x : Basis .periodic L // x.val i = 1}

/-- Number of directed legal transitions at a prescribed site. -/
def flipCount (i : Fin L) : ℕ :=
  Fintype.card {p : Basis .periodic L × Basis .periodic L // ChangesAt i p.1 p.2}

/-- `LegalBridge a z u` tests all adjacent pairs in the order `a`, the
`L` internal bits of `u`, then `z`. Both endpoint bits are prescribed.
For `L = 0` only the edge from `a` to `z` remains. -/
def LegalBridge (a z : Fin 2) (u : Bits L) : Prop :=
  ∀ i : Fin (L + 1), (Fin.cons a u : Bits (L + 1)) i = 0 ∨
    (Fin.snoc u z : Bits (L + 1)) i = 0

instance (a z : Fin 2) : DecidablePred (@LegalBridge L a z) :=
  fun _ => by unfold LegalBridge; infer_instance

theorem legalBridge_cons (a b z : Fin 2) (u : Bits L) :
    LegalBridge a z (Fin.cons b u) ↔ (a = 0 ∨ b = 0) ∧ LegalBridge b z u := by
  simp only [LegalBridge, ← Fin.cons_snoc_eq_snoc_cons]
  rw [Fin.forall_fin_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

/-- The two endpoints of a cut ring copy the same marked site. -/
theorem legal_cons_iff_bridge (a : Fin 2) (u : Bits L) :
    Legal .periodic (Fin.cons a u) ↔ LegalBridge a a u := by
  have step (i : Fin (L + 1)) :
      (Fin.cons a u : Bits (L + 1)) (Chain.offset i 1) =
        (Fin.snoc u a : Bits (L + 1)) i := by
    cases i using Fin.lastCases with
    | last =>
      rw [show Chain.offset (Fin.last L) 1 = 0 from Fin.ext (by simp),
        Fin.cons_zero, Fin.snoc_last]
    | cast j =>
      have e : Chain.offset j.castSucc 1 = j.succ := Fin.ext (by simp)
      rw [e, Fin.cons_succ, Fin.snoc_castSucc]
  simp only [Legal, Boundary.starts, Finset.mem_univ, forall_const, LegalBridge, step]

/-- Number of fillings of `L` interior sites between a fixed left bit
`a` and a fixed right bit `z`. The two endpoints are not counted in `L`. -/
def bridgeCount (L : ℕ) (a z : Fin 2) : ℕ :=
  ∑ u : Bits L, if LegalBridge a z u then 1 else 0

private theorem sum_cons (f : Bits (L + 1) → ℕ) :
    ∑ u, f u = (∑ u : Bits L, f (Fin.cons 0 u)) + ∑ u : Bits L, f (Fin.cons 1 u) := by
  rw [← (Fin.consEquiv (fun _ : Fin (L + 1) => Fin 2)).sum_comp f,
    Fintype.sum_prod_type, Fin.sum_univ_two]
  rfl

private theorem bridgeCount_cons (a z : Fin 2) :
    bridgeCount (L + 1) a z = bridgeCount L 0 z + if a = 0 then bridgeCount L 1 z else 0 := by
  unfold bridgeCount
  rw [sum_cons]
  by_cases h : a = 0 <;> simp [legalBridge_cons, h]

/-- Endpoint counts for `n` internal sites. The two ends are adjacent
when `n = 0`, so two occupied endpoints admit no filling in that case. -/
theorem bridgeCounts (n : ℕ) :
    bridgeCount n 0 0 = Nat.fib (n + 2) ∧ bridgeCount n 1 0 = Nat.fib (n + 1) ∧
    bridgeCount n 0 1 = Nat.fib (n + 1) ∧ bridgeCount n 1 1 = Nat.fib n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rcases ih with ⟨p, q, r, s⟩
    simp only [bridgeCount_cons, p, q, r, s, ite_true, ite_false, one_ne_zero, add_zero]
    rw [Nat.fib_add_two (n := n + 1), Nat.fib_add_two (n := n)]
    simp [add_comm]

/-- The two terms count rings with, respectively, an occupied and an
empty marked site. At length zero the single empty word is counted. -/
theorem periodicCount_eq_fib (L : ℕ) :
    periodicCount L = Nat.fib (L - 1) + Nat.fib (L + 1) := by
  cases L with
  | zero => decide
  | succ n =>
    rw [periodicCount, Fintype.card_subtype, Finset.card_filter, sum_cons]
    simp only [legal_cons_iff_bridge, Nat.add_sub_cancel]
    change bridgeCount n 0 0 + bridgeCount n 1 1 = Nat.fib n + Nat.fib (n + 2)
    rw [(bridgeCounts n).1, (bridgeCounts n).2.2.2, add_comm]

private theorem occupiedCount_zero (n : ℕ) : occupiedCount (0 : Fin (n + 1)) = Nat.fib n := by
  rw [occupiedCount, Fintype.card_congr (Equiv.subtypeSubtypeEquivSubtypeInter
    (@Legal .periodic (n + 1)) (fun x => x 0 = 1)), Fintype.card_subtype,
    Finset.card_filter, sum_cons]
  simp only [legal_cons_iff_bridge, Fin.cons_zero, zero_ne_one, and_false, ite_false, Finset.sum_const_zero,
    zero_add, and_true]
  exact (bridgeCounts n).2.2.2

/-- Fixing any one site to be occupied leaves the same number of words
by translation, including at the periodic seam. -/
theorem occupiedCount_eq_fib (i : Fin L) : occupiedCount i = Nat.fib (L - 1) := by
  cases L with
  | zero => exact Fin.elim0 i
  | succ n =>
    induction i using Fin.induction with
    | zero => exact occupiedCount_zero n
    | succ j ih =>
      rw [← ih, ← Fin.coeSucc_eq_succ]
      exact Fintype.card_congr (Equiv.subtypeEquiv (shiftWord (n + 1)) (fun x => Iff.rfl))

private def removal (i : Fin L) (x y : Basis .periodic L) : ℕ :=
  if x.val i = 1 then if y = eraseSites x {i} then 1 else 0 else 0

private theorem occupied_changes_iff {i : Fin L} {x y : Basis .periodic L}
    (hx : x.val i = 1) : ChangesAt i x y ↔ y = eraseSites x {i} := by
  constructor
  · intro h
    apply Subtype.ext
    funext j
    by_cases e : j = i
    · subst j
      have ne := h.2
      simp only [eraseSites_apply, Finset.mem_singleton, ite_true]
      omega
    simpa [e] using (h.1 j (Ne.symm e)).symm
  · rintro rfl
    exact ⟨fun j hj => by simp [hj.symm], by simp [hx]⟩

private theorem directed (i : Fin L) (x y : Basis .periodic L) :
    (if ChangesAt i x y then 1 else 0) = removal i x y + removal i y x := by
  by_cases hx : x.val i = 1
  · by_cases hy : y.val i = 1
    · have no : ¬ChangesAt i x y := fun h => h.2 (hx.trans hy.symm)
      have no' : ¬ChangesAt i y x := fun h => h.2 (hy.trans hx.symm)
      simp [removal, hx, hy, no, (occupied_changes_iff hx).not.mp no,
        (occupied_changes_iff hy).not.mp no']
    simp [removal, hx, hy, occupied_changes_iff hx]
  by_cases hy : y.val i = 1
  · have swap : ChangesAt i x y ↔ ChangesAt i y x :=
      ⟨fun h => ⟨fun j hj => (h.1 j hj).symm, h.2.symm⟩,
        fun h => ⟨fun j hj => (h.1 j hj).symm, h.2.symm⟩⟩
    simp [removal, hx, hy, swap, occupied_changes_iff hy]
  have no : ¬ChangesAt i x y := fun h => h.2 (by omega)
  simp [removal, hx, hy, no]

/-- Each occupied configuration admits exactly one removal at the marked
site. Reversing each removal counts all insertions. -/
theorem flipCount_eq_fib (i : Fin L) : flipCount i = 2 * Nat.fib (L - 1) := by
  have count : (∑ x : Basis .periodic L, ∑ y, removal i x y) = occupiedCount i := by
    rw [occupiedCount, Fintype.card_subtype, Finset.card_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : x.val i = 1 <;> simp [removal, h]
  rw [flipCount, Fintype.card_subtype, Finset.card_filter, Fintype.sum_prod_type]
  simp only [directed, Finset.sum_add_distrib]
  rw [count, Finset.sum_comm, count, occupiedCount_eq_fib, two_mul]

end Lean4QIntegrability.Blockade
