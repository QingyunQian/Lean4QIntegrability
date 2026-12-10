module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Polynomial

/-! Resolve each local rational R matrix into its identity insertion or its regular swap.
For a fixed choice at every site, the open auxiliary row is a deterministic sequence
of adjacent swaps. Tracing a regular first vertex closes the auxiliary index. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

local notation "scons" => Fin.cons (α := fun _ => Spin)
local notation "ssnoc" => Fin.snoc (α := fun _ => Spin)
local notation "bcons" => Fin.cons (α := fun _ => Bool)

private def kronecker {α : Type*} [DecidableEq α] (a b : α) : ℂ := if a = b then 1 else 0

/-- Count vertices contributing the spectral-parameter term. -/
def insertionCount {N : ℕ} (marks : Fin N → Bool) : ℕ := ∑ i, if marks i then 1 else 0

/-- Read the adjacent pairs from left to right. At an insertion, interchange the next
two entries before passing the second entry to the rest of the row. -/
def insertionSweep : {N : ℕ} → (Fin N → Bool) → Spin → (Fin N → Spin) → Fin (N + 1) → Spin
  | 0, _, a, _ => fun _ => a
  | _ + 1, marks, a, s =>
    if marks 0 then scons (s 0) (insertionSweep (Fin.tail marks) a (Fin.tail s))
    else scons a (insertionSweep (Fin.tail marks) (s 0) (Fin.tail s))

/-- The selected transfer row before normalizing by the regular shift. -/
noncomputable def insertionTransfer {N : ℕ} (marks : Fin N → Bool) : Op Spin (Fin N) :=
  fun s t => ∑ a : Spin, if insertionSweep marks a s = ssnoc t a then 1 else 0

private theorem kronecker_cons (a b : Spin) {N : ℕ} (s t : Fin N → Spin) :
    kronecker (scons a s) (scons b t) = kronecker a b * kronecker s t := by
  by_cases eq : a = b <;> simp [kronecker, Fin.cons_inj, eq]

private theorem vertexSplit (u : ℂ) (s t a b : Spin) : vertex u s t a b =
    u * kronecker s t * kronecker a b + kronecker a t * kronecker s b := by
  fin_cases s <;> fin_cases t <;> fin_cases a <;> fin_cases b <;> simp [vertex, kronecker]

private theorem marked_row_expansion (N : ℕ) (u : ℂ) (s t : Fin N → Spin) (a b : Spin) :
    rowMonodromy u N s t a b = ∑ marks : Fin N → Bool,
      u ^ insertionCount marks * kronecker (insertionSweep marks a s) (ssnoc t b) := by
  induction N generalizing a with
  | zero =>
    have eq : (fun _ : Fin 1 => a) = ssnoc t b ↔ a = b := by
      constructor
      · intro h
        exact congrFun h (Fin.last 0)
      · rintro rfl
        funext i
        fin_cases i
        rfl
    simp [rowMonodromy, insertionCount, insertionSweep, kronecker, Matrix.one_apply, eq]
  | succ N ih =>
    let e := Fin.consEquiv (fun _ : Fin (N + 1) => Bool)
    rw [← e.sum_comp, Fintype.sum_prod_type, Fintype.sum_bool, rowMonodromy, Matrix.mul_apply]
    have split : ssnoc t b = scons (t 0) (ssnoc (Fin.tail t) b) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    have count (m : Bool) (ms : Fin N → Bool) :
        insertionCount (bcons m ms) = (if m then 1 else 0) + insertionCount ms := by
      unfold insertionCount
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
    simp only [e, Fin.consEquiv_apply, count, insertionSweep, Fin.cons_zero, Fin.tail_cons,
      Bool.false_eq_true, ite_false, ite_true, zero_add, pow_add, pow_one, split, kronecker_cons]
    simp only [vertexSplit, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    simp only [kronecker, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    rw [ih, ih]
    by_cases h : s 0 = t 0 <;> by_cases q : a = t 0 <;>
      simp [h, q, kronecker, Finset.mul_sum]

/-- Every homogeneous transfer is the sum over its actual marked local vertices. -/
theorem transfer_insertion_expansion (N : ℕ) (u : ℂ) :
    transfer N u = ∑ marks : Fin N → Bool, u ^ insertionCount marks • insertionTransfer marks := by
  ext s t
  change (∑ a : Spin, rowMonodromy u N s t a a) = _
  simp_rw [marked_row_expansion]
  rw [Finset.sum_comm]
  simp only [insertionTransfer, kronecker, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]

/-- Right normalization by the regular shift, as in the actual transfer polynomial. -/
noncomputable def normalizedInsertion {N : ℕ} (marks : Fin N → Bool) : Op Spin (Fin N) :=
  insertionTransfer marks * (transfer N 0)⁻¹

/-- Only subsets of cardinality k occur in the actual normalized Taylor coefficient. -/
theorem transferCoeff_insertions (N k : ℕ) :
    transferCoeff N k = ∑ marks : Fin N → Bool,
      if insertionCount marks = k then normalizedInsertion marks else 0 := by
  classical
  ext s t
  have polynomial : normalizedPolynomial N s t =
      ∑ marks : Fin N → Bool, Polynomial.monomial (insertionCount marks) (normalizedInsertion marks s t) := by
    apply Polynomial.funext
    intro u
    have eq := congrArg (fun M : Op Spin (Fin N) => M s t) (normalizedPolynomial_eval N u)
    rw [transfer_insertion_expansion, Finset.sum_mul] at eq
    simpa only [Matrix.map_apply, Polynomial.coe_evalRingHom, Matrix.sum_apply, Matrix.smul_mul,
      Matrix.smul_apply, smul_eq_mul, Polynomial.eval_finsetSum, Polynomial.eval_monomial,
      normalizedInsertion, mul_comm] using eq
  change (normalizedPolynomial N s t).coeff k = _
  rw [polynomial, Polynomial.finsetSum_coeff, Matrix.sum_apply]
  apply Finset.sum_congr rfl
  intro marks _
  rw [Polynomial.coeff_monomial_apply]
  split <;> rfl

private theorem close_row {N : ℕ} (t : Fin (N + 1) → Spin) :
    ssnoc (Fin.tail t) (t 0) = t ∘ finRotate (N + 1) := by
  funext k
  refine Fin.lastCases ?_ (fun j => ?_) k
  · simp
  · simp [Fin.tail]

/-- At a regular first vertex the auxiliary trace fixes the incoming auxiliary
spin. The remaining insertions act on the physical row. -/
theorem insertionTransfer_cut {N : ℕ} (marks : Fin N → Bool) (s t : Fin (N + 1) → Spin) :
    insertionTransfer (bcons false marks) s t =
      if insertionSweep marks (s 0) (Fin.tail s) = t ∘ finRotate (N + 1) then 1 else 0 := by
  have split (a : Spin) : ssnoc t a = scons (t 0) (ssnoc (Fin.tail t) a) := by
    rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
  simp only [insertionTransfer, insertionSweep, Fin.cons_zero, Fin.tail_cons, Bool.false_eq_true,
    ite_false, split, Fin.cons_inj, ite_and, Finset.sum_ite_eq', Finset.mem_univ, ite_true, close_row]

/-- After normalization a regular cut leaves exactly the marked nearest-neighbor swaps. -/
theorem normalizedInsertion_cut {N : ℕ} (marks : Fin N → Bool) (s t : Fin (N + 1) → Spin) :
    normalizedInsertion (bcons false marks) s t =
      if insertionSweep marks (s 0) (Fin.tail s) = t then 1 else 0 := by
  rw [normalizedInsertion, transfer_zero_inv _ (by omega), Matrix.mul_apply]
  let r := finRotate (N + 1)
  have cond (v : Fin (N + 1) → Spin) : v ∘ r = t ↔ v = t ∘ r.symm := by
    constructor
    · intro eq
      rw [← eq, Function.comp_assoc, Equiv.self_comp_symm, Function.comp_id]
    · rintro rfl
      simp [Function.comp_assoc]
  have perm (v : Fin (N + 1) → Spin) : sitePermutation r v t =
      if v ∘ r = t then 1 else 0 := by
    simp [sitePermutation, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.arrowCongr]
  change (∑ v, insertionTransfer (bcons false marks) s v * sitePermutation r v t) = _
  simp [insertionTransfer_cut, perm, cond, mul_ite, r, Function.comp_assoc]


end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
