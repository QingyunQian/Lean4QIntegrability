module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.MarkedProduct
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.FormalLog

/-! Keep only marks on a prescribed set of vertices. Once an unmarked vertex opens
the ring, the restricted formal transfer factors into local linear swap terms. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open PowerSeries
local notation "bcons" => Fin.cons (α := fun _ => Bool)

/-- Sites used by an insertion pattern. -/
def insertionSites {N : ℕ} (marks : Fin N → Bool) : Finset (Fin N) :=
  Finset.univ.filter fun i => marks i

theorem insertionSites_card {N : ℕ} (marks : Fin N → Bool) :
    (insertionSites marks).card = insertionCount marks := by
  simp [insertionSites, insertionCount]

/-- Restrict the transfer series by setting the spectral parameter to zero outside S. -/
noncomputable def restrictedTransfer {N : ℕ} (S : Finset (Fin N)) : PowerSeries (Op Spin (Fin N)) :=
  ∑ marks : Fin N → Bool, if insertionSites marks ⊆ S then
    C (normalizedInsertion marks) * X ^ insertionCount marks else 0

/-- With every vertex available this is exactly the normalized physical transfer series. -/
theorem restrictedTransfer_univ (N : ℕ) :
    restrictedTransfer (Finset.univ : Finset (Fin N)) = transferSeries N := by
  apply PowerSeries.ext
  intro k
  rw [restrictedTransfer, map_sum, transferSeries, coeff_mk, transferCoeff_insertions]
  apply Finset.sum_congr rfl
  intro marks _
  simp [eq_comm]

private def markedFactors {R : Type*} [Monoid R] {n : ℕ} (marks : Fin n → Bool) (f : Fin n → R) :
    List R := List.ofFn fun i => if marks i then f i else 1

private theorem markedFactors_cons {R : Type*} [Monoid R] {n : ℕ} (m : Bool)
    (marks : Fin n → Bool) (f : Fin (n + 1) → R) :
    markedFactors (bcons m marks) f = (if m then f 0 else 1) :: markedFactors marks (Fin.tail f) := by
  simp [markedFactors, List.ofFn_succ, Fin.tail]

private theorem markedSites_cons {n : ℕ} (a : Bool) (marks : Fin n → Bool) (S : Finset (Fin (n + 1))) :
    insertionSites (bcons a marks) ⊆ S ↔
      (a = true → 0 ∈ S) ∧ insertionSites marks ⊆ S.preimage Fin.succ (Fin.succ_injective _).injOn := by
  simp only [Finset.subset_iff, insertionSites, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_preimage]
  constructor
  · intro h
    exact ⟨@h 0, fun {i} => @h i.succ⟩
  · rintro ⟨h, q⟩ i
    exact Fin.cases h (fun j => @q j) i

private theorem subset_product {R : Type*} [Semiring R] {n : ℕ} (S : Finset (Fin n)) (f : Fin n → R) :
    (List.ofFn fun i => if i ∈ S then 1 + f i else 1).prod =
      ∑ m : Fin n → Bool, if insertionSites m ⊆ S then (markedFactors m f).prod else 0 := by
  induction n with
  | zero => simp [markedFactors, insertionSites]
  | succ n ih =>
    let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
    let T := S.preimage Fin.succ (Fin.succ_injective _).injOn
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, List.ofFn_succ, List.prod_cons]
    have tail : (List.ofFn fun i : Fin n => if i.succ ∈ S then 1 + f i.succ else 1).prod =
        ∑ m : Fin n → Bool, if insertionSites m ⊆ T then (markedFactors m (Fin.tail f)).prod else 0 :=
      by simpa [T, Fin.tail] using ih T (Fin.tail f)
    rw [tail]
    have distribute (P : Prop) [Decidable P] (u v : R) :
        (if P then u+v else 0) = (if P then u else 0) + (if P then v else 0) := by
      split <;> simp_all
    by_cases start : 0 ∈ S <;> simp [e, markedSites_cons, markedFactors_cons, start,
      T, add_mul, Finset.mul_sum, mul_ite, distribute, Finset.sum_add_distrib, add_comm]

private theorem weighted_factors {R : Type*} [Ring R] {n : ℕ} (m : Fin n → Bool) (f : Fin n → R) :
    (markedFactors m (fun i => (C (f i) * X : PowerSeries R))).prod =
      C (markedFactors m f).prod * X ^ insertionCount m := by
  induction n with
  | zero => simp [insertionCount, markedFactors]
  | succ n ih =>
    rw [← Fin.cons_self_tail m, markedFactors_cons, markedFactors_cons, List.prod_cons, List.prod_cons]
    rw [show Fin.tail (fun i => (C (f i) * X : PowerSeries R)) = (fun i => C (Fin.tail f i) * X) from rfl, ih]
    have count : insertionCount (bcons (m 0) (Fin.tail m)) =
        (if m 0 then 1 else 0) + insertionCount (Fin.tail m) := by
      unfold insertionCount
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    rw [count]
    split <;> simp_all [pow_add, mul_assoc,
      (commute_X (C (markedFactors (Fin.tail m) (Fin.tail f)).prod)).symm.left_comm]

private noncomputable def permHom (N : ℕ) : Equiv.Perm (Fin N) →* Op Spin (Fin N) where
  toFun := sitePermutation
  map_one' := Matrix.permMatrix_one
  map_mul' := sitePermutation_mul

private theorem marked_swaps {n : ℕ} (m : Fin n → Bool) :
    (markedFactors m (fun i => swap (B := Spin) i.castSucc i.succ)).prod =
      normalizedInsertion (bcons false m) := by
  rw [normalizedInsertion_eq_permutation]
  change _ = permHom (n + 1) (insertionPermutation m)
  rw [insertionPermutation, map_list_prod, List.map_ofFn, markedFactors]
  apply congrArg List.prod
  apply congrArg List.ofFn
  funext i
  simp only [Function.comp_apply]
  split
  · rfl
  · exact (map_one (permHom _)).symm

/-- If the first vertex is kept regular, the restricted transfer series is the
ordered product of its allowed nearest-neighbor factors on the opened ring. -/
theorem restrictedTransfer_cut {n : ℕ} (S : Finset (Fin (n + 1))) (cut : 0 ∉ S) :
    restrictedTransfer S = (List.ofFn fun i : Fin n => if i.succ ∈ S then
      1 + C (swap (B := Spin) i.castSucc i.succ) * X else 1).prod := by
  let T := S.preimage Fin.succ (Fin.succ_injective _).injOn
  let f (i : Fin n) : PowerSeries (Op Spin (Fin (n + 1))) := C (swap i.castSucc i.succ) * X
  have prod := subset_product T f
  simp only [T, Finset.mem_preimage, f] at prod
  rw [prod, restrictedTransfer]
  let e := Fin.consEquiv (fun _ : Fin (n + 1) => Bool)
  rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [e, Fin.consEquiv_apply, markedSites_cons, cut, Bool.false_eq_true, imp_false,
    not_false_eq_true, true_and, not_true_eq_false, false_and, ite_false, Finset.sum_const_zero, zero_add]
  apply Finset.sum_congr rfl
  intro m _
  have count : insertionCount (bcons false m) = insertionCount m := by
    unfold insertionCount
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Bool.false_eq_true, ite_false, zero_add, Fin.cons_succ]
  simp only [weighted_factors, marked_swaps, count]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
