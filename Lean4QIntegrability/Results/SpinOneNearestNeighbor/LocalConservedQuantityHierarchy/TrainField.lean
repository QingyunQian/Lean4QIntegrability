module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainCompatible
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module

/-!
# Diagonal fields preserved by the spectral row

The sum of the one-site weights telescopes through the auxiliary
index. Taking the trace closes the row and kills the endpoint terms.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section

def field (v : Site → ℂ) (N : ℕ) : Endo N := ∑ j, Op.site (Matrix.diagonal v) j

def amount (v : Site → ℂ) {N : ℕ} (s : Config N) := ∑ j, v (s j)

def Preserves (v : Site → ℂ) (A : Bond) : Prop :=
  ∀ i j s t : Site, block A s t i j ≠ 0 → v i + v s = v t + v j

private theorem field_eq (v : Site → ℂ) (N : ℕ) :
    field v N = Matrix.diagonal (amount v) := by
  ext s t
  rw [field, Matrix.sum_apply]
  by_cases h : s = t
  · subst t
    rw [Matrix.diagonal_apply_eq, amount]
    apply Finset.sum_congr rfl
    intro i _
    rw [Op.site, Op.tensor_apply, ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
      Function.update_self, Matrix.diagonal_apply_eq]
    suffices (∏ j ∈ Finset.univ.erase i, Function.update (fun _ => (1 : AuxC)) i
        (Matrix.diagonal v) j (s j) (s j)) = 1 by rw [this, mul_one]
    apply Finset.prod_eq_one
    intro j hj
    rw [Function.update_of_ne (Finset.ne_of_mem_erase hj), Matrix.one_apply_eq]
  · rw [Matrix.diagonal_apply_ne _ h]
    obtain ⟨j,hj⟩ : ∃ j, s j ≠ t j := by simpa [funext_iff] using h
    apply Finset.sum_eq_zero
    intro i _
    rw [Op.site, Op.tensor_apply]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    by_cases ji : j = i
    · subst i
      simp [hj]
    · simp [ji, hj]

theorem Preserves.scan {v : Site → ℂ} {A : Bond} (h : Preserves v A)
    (N : ℕ) (s t : Config N) (i j : Site) (ne : Train.scan A N s t i j ≠ 0) :
    v i + amount v s = amount v t + v j := by
  induction N generalizing i with
  | zero =>
    rw [Train.scan, Matrix.one_apply] at ne
    have e : i = j := by by_contra e; simp [e] at ne
    simp [amount, e]
  | succ n ih =>
    rw [Train.scan, Matrix.mul_apply] at ne
    obtain ⟨b,_,hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero ne
    have e := h i b (s 0) (t 0) (left_ne_zero_of_mul hb)
    have f := ih (Fin.tail s) (Fin.tail t) b (right_ne_zero_of_mul hb)
    have step (w : Config (n + 1)) : amount v w = v (w 0) + amount v (Fin.tail w) :=
      Fin.sum_univ_succ _
    rw [step s, step t]
    linear_combination e + f

theorem Preserves.commutes {v : Site → ℂ} {A : Bond} (h : Preserves v A) (N : ℕ) :
    Commute (transfer A N) (field v N) := by
  rw [field_eq]
  change _ * _ = _ * _
  ext s t
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases e : amount v s = amount v t
  · rw [e, mul_comm]
  have vanish : transfer A N s t = 0 := by
    unfold transfer Matrix.trace
    apply Finset.sum_eq_zero
    intro j _
    change Train.scan A N s t j j = 0
    by_contra bad
    have x := h.scan N s t j j bad
    apply e
    rwa [add_comm (v j), add_left_inj] at x
  rw [vanish, zero_mul, mul_zero]

theorem preserves_local {v : Site → ℂ} {P : Gate} (r : regular P)
    (symm : ∀ u, Preserves v (specialize P u)) {m k : ℕ} (fit : k + 2 ≤ m + 1) :
    Commute (localTerm P m k) (field v (m + 1)) := by
  apply commute_total r _ _ k fit
  intro i
  apply eval_commute
  intro u
  rw [value_eq]
  exact (symm u).commutes _

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
