import Lean4QIntegrability.Models.XXZ.Conditions

open Lean4QIntegrability Lean4QIntegrability.XXZ

/-- Evaluate one matrix entry of the family at concrete parameters: unfold the sums over
the sites of a chain of at most three sites, then compare the two complex numbers. -/
macro "expand_entry" : tactic => `(tactic| (
  simp [openFree, family, hamiltonian, Chain.productSum, Chain.productAt, Boundary.starts,
    Op.site, Op.tensor_mul, Chain.offset, Pauli.matrix, Function.update, Matrix.one_apply,
    Finset.sum_filter, Fin.sum_univ_two, Fin.sum_univ_three, Fin.prod_univ_two,
    Fin.prod_univ_three, Complex.ext_iff]
  <;> norm_num))

namespace ReviewChecks

noncomputable def refOneSite : Parameters → (Fin 1 → Fin 2) → (Fin 1 → Fin 2) → ℂ :=
  fun (p : Parameters) (s t : Fin 1 → Fin 2) => if s 0 = t 0 then (if s 0 = 0 then (p.h 1 0 : ℂ) else -(p.h 1 0 : ℂ)) else 0

set_option linter.unusedVariables false in
def refOneSiteHypothesis : Parameters → Prop :=
  fun (p : Parameters) => True

def refSizes : ℕ → Prop :=
  fun (N : ℕ) => 1 ≤ N

theorem sizes (p : Parameters) (N : ℕ) :
    N ∈ (openFree.family p).sizes ↔ refSizes N := Iff.rfl

theorem oneSite (p : Parameters) (_ : refOneSiteHypothesis p) (s t : Fin 1 → Fin 2) :
    (openFree.family p).hamiltonian 1 (by change 0 < 1; decide) s t = refOneSite p s t := by
  have hs : ∀ u : Fin 1 → Fin 2, u 0 = 0 ∨ u 0 = 1 := fun u => by
    generalize u 0 = a
    fin_cases a <;> simp
  rcases hs s with a | a <;> rcases hs t with c | c <;>
    simp [refOneSite, openFree, family, hamiltonian, Chain.productSum, Boundary.starts,
      Op.site, Pauli.matrix, a, c]

end ReviewChecks
