module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Insertions
import Mathlib.GroupTheory.Perm.Fin

/-! The operator of a marked row at a regular cut is an ordered product of the
selected adjacent physical transpositions. The order follows the directed ring. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

local notation "scons" => Fin.cons (α := fun _ => Spin)
local notation "bcons" => Fin.cons (α := fun _ => Bool)

private def keepFirst {N : ℕ} : Equiv.Perm (Fin N) →* Equiv.Perm (Fin (N + 1)) where
  toFun e := Equiv.Perm.decomposeFin.symm (0,e)
  map_one' := by simp; rfl
  map_mul' a b := by
    ext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [Equiv.Perm.mul_apply]

private theorem keepFirst_swap {N : ℕ} (a b : Fin N) :
    keepFirst (Equiv.swap a b) = Equiv.swap a.succ b.succ := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [keepFirst, Equiv.swap_apply_of_ne_of_ne (Ne.symm a.succ_ne_zero) (Ne.symm b.succ_ne_zero)]
  · simp only [keepFirst, MonoidHom.coe_mk, OneHom.coe_mk, Equiv.Perm.decomposeFin_symm_apply_succ,
      Equiv.swap_self, Equiv.refl_apply]
    by_cases h : j = a <;> by_cases q : j = b <;> simp [Equiv.swap_apply_def, h, q]

/-- At each marked vertex swap the preceding spin with its successor. At a cut
the physical chain can be read in open order. -/
noncomputable def insertionPermutation {N : ℕ} (marks : Fin N → Bool) : Equiv.Perm (Fin (N + 1)) :=
  (List.ofFn fun i : Fin N => if marks i then Equiv.swap i.castSucc i.succ else 1).prod

private theorem permutation_succ {N : ℕ} (marks : Fin (N + 1) → Bool) :
    insertionPermutation marks = (if marks 0 then Equiv.swap 0 1 else 1) *
      keepFirst (insertionPermutation (Fin.tail marks)) := by
  unfold insertionPermutation
  rw [List.ofFn_succ, List.prod_cons, map_list_prod, List.map_ofFn]
  congr 2
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply, Fin.tail]
  split <;> simp_all [keepFirst_swap]

private theorem cons_keepFirst {N : ℕ} (x : Spin) (xs : Fin N → Spin) (e : Equiv.Perm (Fin N)) :
    scons x xs ∘ keepFirst e = scons x (xs ∘ e) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [keepFirst]

private theorem swap_first_two {N : ℕ} (a b : Spin) (xs : Fin N → Spin) :
    scons a (scons b xs) ∘ Equiv.swap 0 1 = scons b (scons a xs) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun k => ?_) j) i
  · simp
  · simp
  · have ne : k.succ.succ ≠ (1 : Fin (N + 2)) := fun e => k.succ_ne_zero (Fin.succ_inj.mp e)
    simp [Equiv.swap_apply_of_ne_of_ne k.succ.succ_ne_zero ne]

private theorem sweep_eq_permutation {N : ℕ} (marks : Fin N → Bool) (a : Spin) (s : Fin N → Spin) :
    insertionSweep marks a s = scons a s ∘ insertionPermutation marks := by
  induction N generalizing a with
  | zero =>
    funext j
    fin_cases j
    simp [insertionSweep, insertionPermutation]
  | succ N ih =>
    rw [permutation_succ]
    have comp (y : Fin (N + 2) → Spin) (e f : Equiv.Perm (Fin (N + 2))) :
        y ∘ (e*f) = (y ∘ e) ∘ f := rfl
    by_cases marked : marks 0 = true
    · rw [ite_eq_left marked, comp, ← Fin.cons_self_tail s, swap_first_two, cons_keepFirst]
      simp only [insertionSweep, marked, ite_true, Fin.cons_zero, Fin.tail_cons, ih]
    · rw [ite_eq_right marked, one_mul, cons_keepFirst]
      simp only [insertionSweep, marked, Bool.false_eq_true, ite_false, ih, Fin.cons_self_tail]

/-- The normalized insertion operator itself equals the ordered physical swap permutation. -/
theorem normalizedInsertion_eq_permutation {N : ℕ} (marks : Fin N → Bool) :
    normalizedInsertion (bcons false marks) = sitePermutation (insertionPermutation marks) := by
  ext s t
  rw [normalizedInsertion_cut, sweep_eq_permutation, Fin.cons_self_tail]
  simp [sitePermutation, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.arrowCongr]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
