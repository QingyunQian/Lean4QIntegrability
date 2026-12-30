module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainJoint
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Adjugate

/-!
# Exchange of two auxiliary rows

Use the order (second auxiliary, first auxiliary). The local identity
is then the braided Yang–Baxter equation on three consecutive indices.
Multiplying by the adjugate retains the exceptional spectral parameters.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open scoped Kronecker

abbrev AuxC := Matrix Site Site ℂ
abbrev Pair := Site × Site
abbrev Aux2 := Matrix Pair Pair ℂ

def specialize (P : Gate) (u : ℂ) : Bond := P.map (Polynomial.evalRingHom u)

def block (A : Bond) (s t : Site) : AuxC := fun i j => A ![i,s] ![t,j]

def scan (A : Bond) : (N : ℕ) → Config N → Config N → AuxC
  | 0, _, _ => 1
  | n + 1, s, t => block A (s 0) (t 0) * scan A n (Fin.tail s) (Fin.tail t)

def transfer (A : Bond) (N : ℕ) : Endo N := fun s t => (scan A N s t).trace

theorem scan_prod (A : Bond) (N : ℕ) (s t : Config N) :
    scan A N s t = (List.ofFn fun i => block A (s i) (t i)).prod := by
  induction N with
  | zero => simp [scan]
  | succ n ih =>
    rw [scan, ih, List.ofFn_succ, List.prod_cons]
    rfl

theorem mono_spec (P : Gate) (u : ℂ) (m : ℕ) (s t : Config (m + 1)) :
    (mono P P m s t).map (Polynomial.evalRingHom u) = scan (specialize P u) (m + 1) s t := by
  induction m with
  | zero =>
    rw [mono, List.ofFn_zero, List.prod_nil, one_mul, scan, scan, mul_one]
    rfl
  | succ n ih =>
    rw [mono_succ, Matrix.map_mul, ih, scan]
    rfl

theorem value_eq (P : Gate) (u : ℂ) (m : ℕ) :
    value P m u = transfer (specialize P u) (m + 1) := by
  ext s t
  change Polynomial.evalRingHom u (mono P P m s t).trace = _
  rw [AddMonoidHom.map_trace, mono_spec]
  rfl

def doubleRow {α : Type} [Fintype α] (A B : α → α → AuxC) (s t : α) : Aux2 :=
  ∑ z, B z t ⊗ₖ A s z

theorem double_succ (A B : Bond) (N : ℕ) (s t : Config (N + 1)) :
    doubleRow (scan A (N + 1)) (scan B (N + 1)) s t =
      doubleRow (block A) (block B) (s 0) (t 0) *
        doubleRow (scan A N) (scan B N) (Fin.tail s) (Fin.tail t) := by
  unfold doubleRow
  rw [← (Fin.consEquiv (fun _ : Fin (N + 1) => Site)).sum_comp]
  simp only [Fintype.sum_prod_type, Fin.consEquiv_apply, scan, Fin.cons_zero, Fin.tail_cons,
    Matrix.mul_kronecker_mul, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

theorem pass (A B : Bond) (E : Aux2)
    (localEq : ∀ s t, E * doubleRow (block A) (block B) s t =
      doubleRow (block B) (block A) s t * E) (N : ℕ) (s t : Config N) :
    E * doubleRow (scan A N) (scan B N) s t = doubleRow (scan B N) (scan A N) s t * E := by
  induction N with
  | zero => simp [doubleRow, scan]
  | succ n ih =>
    rw [double_succ, double_succ, ← mul_assoc, localEq, mul_assoc, ih, ← mul_assoc]

theorem exchange (A B : Bond) (E : Aux2)
    (localEq : ∀ s t, E * doubleRow (block A) (block B) s t =
      doubleRow (block B) (block A) s t * E) (N : ℕ) :
    E.det • (transfer A N * transfer B N) = E.det • (transfer B N * transfer A N) := by
  ext s t
  have eq := congrArg (fun X : Aux2 => Matrix.trace (X * E.adjugate)) (pass A B E localEq N s t)
  change Matrix.trace (E * doubleRow (scan A N) (scan B N) s t * E.adjugate) =
    Matrix.trace (doubleRow (scan B N) (scan A N) s t * E * E.adjugate) at eq
  rw [Matrix.trace_mul_cycle, Matrix.adjugate_mul, Matrix.smul_mul, Matrix.one_mul,
    Matrix.mul_assoc (doubleRow _ _ _ _), Matrix.mul_adjugate, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_smul] at eq
  simpa [doubleRow, Matrix.trace_kronecker, Matrix.trace_sum, Matrix.mul_apply, transfer,
    mul_comm] using eq

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
