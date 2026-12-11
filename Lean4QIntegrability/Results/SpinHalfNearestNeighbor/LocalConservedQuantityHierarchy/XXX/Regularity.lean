module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX.Transfer
public import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Logic.Equiv.Fin.Rotate

/-! Regularity of the auxiliary-space transfer matrix at zero spectral parameter. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX

open Matrix
open scoped Matrix.Norms.Elementwise

local notation "scons" => Fin.cons (α := fun _ => Spin)
local notation "ssnoc" => Fin.snoc (α := fun _ => Spin)

private def delta {α : Type*} [DecidableEq α] (a b : α) : ℂ := if a = b then 1 else 0

private theorem delta_cons {N : ℕ} (a b : Spin) (s t : Fin N → Spin) :
    delta (scons a s) (scons b t) = delta a b * delta s t := by
  by_cases h : a = b <;> simp [delta, Fin.cons_inj, h]

private theorem vertex_zero (s t a b : Spin) : vertex 0 s t a b = delta a t * delta b s := by
  by_cases h : a = t <;> simp [vertex, delta, h, eq_comm]

private theorem delta_sum (a : Spin) (f : Spin → ℂ) : (∑ i, delta i a * f i) = f a := by
  simp [delta, ite_mul]

/-- At zero coupling each vertex simply exchanges its auxiliary and physical spins. -/
theorem rowMonodromy_zero_apply (N : ℕ) (s t : Fin N → Spin) (a b : Spin) :
    rowMonodromy 0 N s t a b = if scons a s = ssnoc t b then 1 else 0 := by
  change _ = delta (scons a s) (ssnoc t b)
  induction N generalizing a with
  | zero =>
    have eq : scons a s = ssnoc t b ↔ a = b := by
      constructor
      · intro h
        exact congrFun h 0
      · rintro rfl
        funext i
        fin_cases i
        rfl
    simp [rowMonodromy, delta, Matrix.one_apply, eq]
  | succ N ih =>
    rw [rowMonodromy, Matrix.mul_apply]
    simp only [vertex_zero, mul_assoc, ← Finset.mul_sum, delta_sum, ih]
    have split : ssnoc t b = scons (t 0) (ssnoc (Fin.tail t) b) := by
      rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
    rw [split, delta_cons, Fin.cons_self_tail]

private theorem closed_configuration {N : ℕ} (s t : Fin (N + 1) → Spin) (a : Spin) :
    scons a s = ssnoc t a ↔ a = s (Fin.last N) ∧ s ∘ (finRotate (N + 1)).symm = t := by
  conv_lhs => lhs; rw [← Fin.snoc_init_self (scons a s)]
  rw [Fin.snoc_inj, Fin.cons_last]
  by_cases h : a = s (Fin.last N)
  · subst a
    have e : Fin.init (scons (s (Fin.last N)) s) = s ∘ (finRotate (N + 1)).symm := by
      funext i
      obtain ⟨j, rfl⟩ := (finRotate (N + 1)).surjective i
      rw [Function.comp_apply, Equiv.symm_apply_apply]
      refine Fin.lastCases ?_ (fun k => ?_) j
      · rw [finRotate_last]; rfl
      · rw [show finRotate _ k.castSucc = k.succ from finRotate_of_lt k.isLt]; rfl
    simp [e]
  · simp [h, Ne.symm h]

/-- At the regular point the transfer is the cyclic permutation whose column is read
one site behind the row. This fixes the orientation of the periodic product. -/
theorem transfer_zero (N : ℕ) (hN : 0 < N) :
    transfer N 0 = sitePermutation (finRotate N).symm := by
  obtain ⟨N, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  ext s t
  change (∑ a, rowMonodromy 0 (N + 1) s t a a) = _
  simp only [rowMonodromy_zero_apply, closed_configuration]
  by_cases h : s ∘ (finRotate (N + 1)).symm = t <;>
    simp [h, sitePermutation, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.arrowCongr]


/-- Swap adjacent positions in the open auxiliary–physical row. -/
private def adjacent {N : ℕ} (i : Fin N) (x : Fin (N + 1) → Spin) : Fin (N + 1) → Spin :=
  x ∘ Equiv.swap i.castSucc i.succ

private theorem adjacent_zero {N : ℕ} (a b : Spin) (s : Fin N → Spin) :
    adjacent (0 : Fin (N + 1)) (scons a (scons b s)) = scons b (scons a s) := by
  funext k
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun q => ?_) j) k
  · simp [adjacent]
  · simp [adjacent]
  · have ne : q.succ.succ ≠ (1 : Fin (N + 2)) := fun e => q.succ_ne_zero (Fin.succ_inj.mp e)
    simp [adjacent, Equiv.swap_apply_def, ne]

private theorem adjacent_succ {N : ℕ} (a : Spin) (s : Fin (N + 1) → Spin) (i : Fin N) :
    adjacent i.succ (scons a s) = scons a (adjacent i s) := by
  funext k
  refine Fin.cases ?_ (fun j => ?_) k
  · simp [adjacent, Equiv.swap_apply_def, Ne.symm i.castSucc.succ_ne_zero, Ne.symm i.succ.succ_ne_zero]
  · simp only [adjacent, Function.comp_apply, Equiv.swap_apply_def, ← Fin.succ_castSucc,
      Fin.succ_inj, Fin.cons_succ]
    split_ifs <;> rfl

private def markedRow {N : ℕ} (s t : Fin N → Spin) (a b : Spin) : ℂ :=
  ∑ i : Fin N, delta (adjacent i (scons a s)) (ssnoc t b)

private theorem markedRow_succ {N : ℕ} (s t : Fin (N + 1) → Spin) (a b : Spin) :
    markedRow s t a b = delta (s 0) (t 0) * rowMonodromy 0 N (Fin.tail s) (Fin.tail t) a b +
      delta a (t 0) * markedRow (Fin.tail s) (Fin.tail t) (s 0) b := by
  have split : ssnoc t b = scons (t 0) (ssnoc (Fin.tail t) b) := by
    rw [Fin.cons_snoc_eq_snoc_cons, Fin.cons_self_tail]
  rw [markedRow, Fin.sum_univ_succ, split, ← Fin.cons_self_tail s, adjacent_zero, delta_cons]
  simp only [adjacent_succ, delta_cons, Fin.cons_zero, Fin.tail_cons, markedRow, Finset.mul_sum,
    rowMonodromy_zero_apply]
  rfl

private theorem vertex_hasDerivAt_zero (s t a b : Spin) :
    HasDerivAt (fun u : ℂ => vertex u s t a b) (delta a b * delta s t) 0 := by
  let constant : ℂ := if a = t ∧ s = b then 1 else 0
  by_cases h : a = b ∧ s = t
  · simpa [vertex, delta, constant, h.1, h.2] using (hasDerivAt_id' (0 : ℂ)).add_const constant
  · have z : delta a b * delta s t = 0 := by
      by_cases e : a = b
      · simp [delta, e, show s ≠ t from fun f => h ⟨e, f⟩]
      · simp [delta, e]
    simpa only [vertex, ite_eq_right h, zero_add, z, constant] using hasDerivAt_const (0 : ℂ) constant

private theorem row_hasDerivAt_zero (N : ℕ) (s t : Fin N → Spin) (a b : Spin) :
    HasDerivAt (fun u : ℂ => rowMonodromy u N s t a b) (markedRow s t a b) 0 := by
  induction N generalizing a with
  | zero => simpa [rowMonodromy, markedRow] using (hasDerivAt_const (0 : ℂ) ((1 : Aux) a b))
  | succ N ih =>
    have d := HasDerivAt.fun_sum (u := Finset.univ) fun i _ =>
      (vertex_hasDerivAt_zero (s 0) (t 0) a i).mul (ih (Fin.tail s) (Fin.tail t) i)
    convert d using 1
    · funext u
      simp [rowMonodromy, Matrix.mul_apply]
    rw [markedRow_succ, Finset.sum_add_distrib]
    simp only [vertex_zero, mul_assoc, ← Finset.mul_sum, delta_sum]
    congr 1
    rw [Finset.sum_eq_single a]
    · simp [delta]
    · intro i _ ne
      simp [delta, ne.symm]
    · simp


private theorem delta_snoc {N : ℕ} (a b : Spin) (s t : Fin N → Spin) :
    delta (ssnoc s a) (ssnoc t b) = delta a b * delta s t := by
  by_cases h : a = b <;> simp [delta, Fin.snoc_inj, h]

private theorem swap_ends {N : ℕ} (h l : Spin) (m : Fin N → Spin) :
    scons h (ssnoc m l) ∘ Equiv.swap (Fin.last (N + 1)) 0 = scons l (ssnoc m h) := by
  funext k
  refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun i => ?_) j) k
  · simp [Fin.cons_last]
  · simp [Fin.succ_last]
  · have ne : i.castSucc.succ ≠ Fin.last (N + 1) := by
      intro e
      have := congrArg Fin.val e
      simp at this
      omega
    simp [Equiv.swap_apply_of_ne_of_ne ne (Fin.succ_ne_zero _)]

private theorem trace_first_marked {N : ℕ} (s t : Fin (N + 2) → Spin) :
    (∑ a, delta (adjacent (0 : Fin (N + 2)) (scons a s)) (ssnoc t a)) =
      transfer (N + 2) 0 (s ∘ Equiv.swap (Fin.last (N + 1)) 0) t := by
  obtain ⟨h, m, l, rfl⟩ : ∃ (h : Spin) (m : Fin N → Spin) (l : Spin), s = scons h (ssnoc m l) :=
    ⟨s 0, Fin.init (Fin.tail s), Fin.tail s (Fin.last N), by rw [Fin.snoc_init_self, Fin.cons_self_tail]⟩
  rw [swap_ends]
  change _ = ∑ a, rowMonodromy 0 (N + 2) (scons l (ssnoc m h)) t a a
  simp_rw [adjacent_zero]
  simp only [rowMonodromy_zero_apply, Fin.cons_snoc_eq_snoc_cons]
  change _ = ∑ a, delta (ssnoc (scons a (scons l m)) h) (ssnoc t a)
  simp only [delta_snoc]
  conv_lhs => arg 2; ext a; rw [show delta l a = delta a l by simp [delta, eq_comm]]
  conv_rhs => arg 2; ext a; rw [show delta h a = delta a h by simp [delta, eq_comm]]
  rw [delta_sum, delta_sum]

private theorem trace_succ_marked {N : ℕ} (s t : Fin (N + 1) → Spin) (i : Fin N) :
    (∑ a, delta (adjacent i.succ (scons a s)) (ssnoc t a)) =
      transfer (N + 1) 0 (s ∘ Equiv.swap i.castSucc i.succ) t := by
  change _ = ∑ a, rowMonodromy 0 (N + 1) _ t a a
  simp only [rowMonodromy_zero_apply, adjacent_succ]
  rfl


/-- The oriented swap sum counts the two bonds of a two-site ring separately. -/
noncomputable def nearestSwapSum (N : ℕ) : Op Spin (Fin N) :=
  ∑ i, swap ((finRotate N).symm i) i

private theorem swap_mul_apply {N : ℕ} (a b : Fin N) (A : Op Spin (Fin N)) (s t : Fin N → Spin) :
    (swap (B := Spin) a b * A) s t = A (s ∘ Equiv.swap a b) t := by
  simp [Matrix.mul_apply, swap_apply, ite_mul]

/-- At the regular point a differentiated vertex gives the preceding oriented bond. -/
theorem transfer_hasDerivAt_zero (N : ℕ) (hN : 2 ≤ N) :
    HasDerivAt (transfer N) (nearestSwapSum N * transfer N 0) 0 := by
  obtain ⟨N, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
  apply hasDerivAt_pi.mpr
  intro s
  apply hasDerivAt_pi.mpr
  intro t
  change HasDerivAt (fun u => ∑ a, rowMonodromy u (N + 2) s t a a) _ 0
  have d := HasDerivAt.fun_sum (u := Finset.univ) fun a _ => row_hasDerivAt_zero (N + 2) s t a a
  convert d using 1
  simp only [nearestSwapSum, Finset.sum_mul, Matrix.sum_apply, markedRow]
  rw [Finset.sum_comm (f := fun a (i : Fin (N + 2)) => delta (adjacent i (scons a s)) (ssnoc t a))]
  apply Finset.sum_congr rfl
  intro i _
  rw [swap_mul_apply]
  refine Fin.cases ?_ (fun j => ?_) i
  · have prev : (finRotate (N + 2)).symm 0 = Fin.last (N + 1) :=
      (finRotate _).symm_apply_eq.mpr finRotate_last.symm
    rw [prev, trace_first_marked]
  · have prev : (finRotate (N + 2)).symm j.succ = j.castSucc :=
      (finRotate _).symm_apply_eq.mpr (finRotate_of_lt j.isLt).symm
    rw [prev, trace_succ_marked]

/-- The inverse transfer at zero translates in the opposite direction. -/
theorem transfer_zero_inv (N : ℕ) (hN : 0 < N) :
    (transfer N 0)⁻¹ = sitePermutation (finRotate N) := by
  apply Matrix.inv_eq_right_inv
  rw [transfer_zero N hN, ← sitePermutation_mul]
  change sitePermutation (B := Spin) ((finRotate N)⁻¹ * finRotate N) = 1
  rw [inv_mul_cancel]
  exact Matrix.permMatrix_one (n := Fin N → Spin) (R := ℂ)

/-- The right logarithmic derivative is exactly the nearest-neighbor exchange sum. -/
theorem logarithmic_derivative_zero (N : ℕ) (hN : 2 ≤ N) :
    deriv (transfer N) 0 * (transfer N 0)⁻¹ = nearestSwapSum N := by
  have d : deriv (transfer N) 0 = nearestSwapSum N * transfer N 0 := (transfer_hasDerivAt_zero N hN).deriv
  rw [d, Matrix.mul_assoc,
    transfer_zero_inv N (by omega), transfer_zero N (by omega), ← sitePermutation_mul]
  change _ * sitePermutation (B := Spin) ((finRotate N)⁻¹ * finRotate N) = _
  rw [inv_mul_cancel, show sitePermutation (B := Spin) (1 : Equiv.Perm (Fin N)) = 1 from
    Matrix.permMatrix_one (n := Fin N → Spin) (R := ℂ), mul_one]


end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXX
