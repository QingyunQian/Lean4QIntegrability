module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.ClusterLog
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! Disconnected marked sets have zero mixed logarithmic difference. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

/-- Boolean-lattice Möbius difference at a finite set of marked positions. -/
def mixedDifference {ι A : Type*} [AddCommGroup A] (s : Finset ι) (f : Finset ι → A) : A :=
  ∑ t ∈ s.powerset, ((-1 : ℤ) ^ (s.card - t.card)) • f t

/-- Complex scalars give the same sign convention as the integral difference. -/
theorem mixedDifference_eq_complex {ι A : Type*} [AddCommGroup A] [Module ℂ A]
    (s : Finset ι) (f : Finset ι → A) : mixedDifference s f =
      ∑ t ∈ s.powerset, ((-1 : ℂ) ^ (s.card - t.card)) • f t := by
  simp only [mixedDifference, ← Int.cast_smul_eq_zsmul ℂ, Int.cast_pow, Int.cast_neg, Int.cast_one]

private theorem mixedDifference_ignores {ι A : Type*} [DecidableEq ι] [AddCommGroup A]
    {s : Finset ι} {i : ι} (hi : i ∈ s) (f : Finset ι → A)
    (ignore : ∀ t ⊆ s.erase i, f (insert i t) = f t) : mixedDifference s f = 0 := by
  let e := s.erase i
  have he : i ∉ e := Finset.notMem_erase i s
  have eq : insert i e = s := Finset.insert_erase hi
  unfold mixedDifference
  rw [← eq, Finset.sum_powerset_insert he, Finset.card_insert_of_notMem he, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro t ht
  have sub : t ⊆ e := Finset.mem_powerset.mp ht
  have nt : i ∉ t := fun mem => he (sub mem)
  have size := Finset.card_le_card sub
  rw [ignore t sub, Finset.card_insert_of_notMem nt,
    show e.card + 1 - t.card = (e.card - t.card) + 1 by omega,
    show e.card + 1 - (t.card + 1) = e.card - t.card by omega, pow_succ]
  simp

/-- A function that splits into two summands depending on disjoint nonempty
sets has vanishing mixed difference on their union. -/
theorem mixedDifference_split {ι A : Type*} [DecidableEq ι] [AddCommGroup A]
    (a b : Finset ι) (ha : a.Nonempty) (hb : b.Nonempty) (disjoint : Disjoint a b)
    (f g h : Finset ι → A)
    (split : ∀ t ⊆ a ∪ b, f t = g (t ∩ a) + h (t ∩ b)) :
    mixedDifference (a ∪ b) f = 0 := by
  obtain ⟨i, ia⟩ := ha
  obtain ⟨j, jb⟩ := hb
  have ja : j ∉ a := fun mem => Finset.disjoint_left.mp disjoint mem jb
  have ib : i ∉ b := Finset.disjoint_left.mp disjoint ia
  have ignore {c : Finset ι} {x : ι} (xc : x ∉ c) (t : Finset ι) : insert x t ∩ c = t ∩ c := by
    ext z
    by_cases zx : z = x <;> simp [zx, xc]
  have first := mixedDifference_ignores (s := a ∪ b) (Finset.mem_union_right a jb)
    (fun t => g (t ∩ a)) (fun t _ => congrArg g (ignore ja t))
  have second := mixedDifference_ignores (s := a ∪ b) (Finset.mem_union_left b ia)
    (fun t => h (t ∩ b)) (fun t _ => congrArg h (ignore ib t))
  have add : mixedDifference (a ∪ b) f =
      mixedDifference (a ∪ b) (fun t => g (t ∩ a)) +
      mixedDifference (a ∪ b) (fun t => h (t ∩ b)) := by
    unfold mixedDifference
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro t ht
    rw [split t (Finset.mem_powerset.mp ht), smul_add]
  rw [add, first, second, add_zero]

/-- At every logarithmic order, any restriction factoring over two disjoint nonempty
sets has zero mixed contribution. Only the two factors must commute. -/
theorem mixedDifference_log_of_factorization {ι A : Type*} [DecidableEq ι] [Ring A] [Algebra ℂ A]
    (a b : Finset ι) (ha : a.Nonempty) (hb : b.Nonempty) (disjoint : Disjoint a b)
    (F L R : Finset ι → PowerSeries A) (n : ℕ)
    (factor : ∀ t ⊆ a ∪ b, F t = L (t ∩ a) * R (t ∩ b))
    (units : ∀ t ⊆ a ∪ b, PowerSeries.coeff 0 (L (t ∩ a)) = 1 ∧ PowerSeries.coeff 0 (R (t ∩ b)) = 1)
    (comm : ∀ t ⊆ a ∪ b, Commute (L (t ∩ a)) (R (t ∩ b))) :
    mixedDifference (a ∪ b) (fun t => finiteLogCoeff (F t) n) = 0 := by
  apply mixedDifference_split a b ha hb disjoint _ (fun t => finiteLogCoeff (L t) n)
    (fun t => finiteLogCoeff (R t) n)
  intro t ht
  rw [factor t ht]
  exact finiteLogCoeff_mul _ _ (units t ht).1 (units t ht).2 (comm t ht) n

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
