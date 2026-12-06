module

public import Lean4QIntegrability.Knowledge.Pauli.Multilinear
public import Lean4QIntegrability.Knowledge.Pauli.FramedWord
public import Mathlib.Algebra.BigOperators.Fin

@[expose] public section

namespace Lean4QIntegrability

open Chain (offset)

theorem contract_cons {n} (c : PauliWord (n + 1) → ℂ) (a : LocalProbe) (A : Fin n → LocalProbe) :
    contract c (Fin.cons a A) = ∑ p : Pauli, a p * contract (fun w => c (Fin.cons p w)) A := by
  classical
  rw [contract, ← (Fin.consEquiv (fun _ : Fin (n+1) => Pauli)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply,contract,probeWeight,Fin.prod_univ_succ,Fin.cons_zero,Fin.cons_succ,
    Finset.mul_sum,mul_assoc]

theorem contract_snoc {n} (c : PauliWord (n + 1) → ℂ) (a : LocalProbe) (A : Fin n → LocalProbe) :
    contract c (Fin.snoc A a) = ∑ p : Pauli, a p * contract (fun w => c (Fin.snoc w p)) A := by
  classical
  rw [contract, ← (Fin.snocEquiv (fun _ : Fin (n+1) => Pauli)).sum_comp]
  rw [Fintype.sum_prod_type]
  simp only [Fin.snocEquiv_apply,contract,probeWeight,Fin.prod_univ_castSucc,Fin.snoc_last,Fin.snoc_castSucc,
    Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro p _
  apply Finset.sum_congr rfl
  intro w _
  ring

noncomputable def placedContract {N n} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (A : Fin n → LocalProbe) : ℂ :=
  contract (fun w => (placed s w).coeff Q) A

theorem placedContract_cons_I {N n} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (A : Fin n → LocalProbe)
    (hn : 0 < n) (fits : n + 1 ≤ N) :
    placedContract Q s (Fin.cons (.literal .I) A) = placedContract Q (offset s 1) A := by
  simp [placedContract,contract_cons,LocalProbe.literal,placed_cons_I s _ hn fits]

theorem placedContract_snoc_I {N n} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (A : Fin n → LocalProbe)
    (fits : n + 1 ≤ N) : placedContract Q s (Fin.snoc A (.literal .I)) = placedContract Q s A := by
  simp [placedContract,contract_snoc,LocalProbe.literal,placed_snoc_I s _ fits]

end Lean4QIntegrability
