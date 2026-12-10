module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Endpoint

/-! The endpoint row is built from the regular additive R-matrix P−u (Z⊗Z).
The Yang–Baxter equation holds before taking the auxiliary trace. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint

open XXX (Spin Aux swap swap_apply)
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Product of the two Pauli Z eigenvalues, with the other tensor legs fixed. -/
noncomputable def zPair (a b : ι) : Op Spin ι :=
  Matrix.diagonal fun s => if s a = s b then 1 else -1

/-- Additive regular R at the anisotropy K/J = −1. -/
noncomputable def rMatrix (a b : ι) (u : ℂ) : Op Spin ι := swap a b - u • zPair a b

/-- At the regular point the local R is exactly the swap. -/
theorem regular (a b : ι) : rMatrix a b 0 = swap a b := by simp [rMatrix]

/-- The actual endpoint transfer uses the auxiliary–physical entries of the additive R. -/
theorem vertex_eq_rMatrix (u : ℂ) (s t a b : Spin) :
    vertex u s t a b = rMatrix (0 : Fin 2) 1 u ![a,s] ![b,t] := by
  fin_cases a <;> fin_cases b <;> fin_cases s <;> fin_cases t <;>
    simp [vertex, weights, rMatrix, zPair, Matrix.sub_apply, Matrix.smul_apply, swap_apply,
      funext_iff, Fin.forall_fin_succ, Function.comp_def, Equiv.swap_apply_def]

private theorem left_action (a b : ι) (u : ℂ) (M : Op Spin ι) (s t : ι → Spin) :
    (rMatrix a b u * M) s t = M (s ∘ Equiv.swap a b) t -
        u * ((if s a = s b then 1 else -1) * M s t) := by
  have act : (swap (B := Spin) a b * M) s t = M (s ∘ Equiv.swap a b) t := by
    simp [Matrix.mul_apply, swap_apply, ite_mul]
  simp only [rMatrix, sub_mul, Matrix.smul_mul, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, zPair, Matrix.diagonal_mul, act]

private theorem swap01 (a b c : Spin) :
    (![a,b,c] : Fin 3 → Spin) ∘ Equiv.swap 0 1 = ![b,a,c] := by
  funext i; fin_cases i <;> rfl

private theorem swap02 (a b c : Spin) :
    (![a,b,c] : Fin 3 → Spin) ∘ Equiv.swap 0 2 = ![c,b,a] := by
  funext i; fin_cases i <;> rfl

private theorem swap12 (a b c : Spin) :
    (![a,b,c] : Fin 3 → Spin) ∘ Equiv.swap 1 2 = ![a,c,b] := by
  funext i; fin_cases i <;> rfl

/-- Additive spectral Yang–Baxter equation, including zero and coincident parameters. -/
theorem yangBaxter (u v : ℂ) :
    rMatrix (0 : Fin 3) 1 u * rMatrix 0 2 (u+v) * rMatrix 1 2 v =
      rMatrix 1 2 v * rMatrix 0 2 (u+v) * rMatrix 0 1 u := by
  have action (M : Op Spin (Fin 3)) :
      rMatrix 0 1 u * (rMatrix 0 2 (u+v) * (rMatrix 1 2 v * M)) =
        rMatrix 1 2 v * (rMatrix 0 2 (u+v) * (rMatrix 0 1 u * M)) := by
    ext s t
    obtain ⟨a, b, c, rfl⟩ : ∃ a b c, s = ![a,b,c] := by
      exact ⟨s 0, s 1, s 2, funext (fun i => by fin_cases i <;> rfl)⟩
    simp only [left_action, swap01, swap02, swap12, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    fin_cases a <;> fin_cases b <;> fin_cases c <;> norm_num <;> ring
  simpa only [mul_one, Matrix.mul_assoc] using action 1

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.NegativeEndpoint
