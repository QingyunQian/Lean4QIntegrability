module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Basic
public import Lean4QIntegrability.Knowledge.Pauli.Window
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Commutator

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

private theorem embed_placed {N m : ℕ} (hm : m ≤ N) (j : Fin N) (v : PauliWord m) :
    Op.embed (Chain.shift j hm) v.matrix = (placed j v).matrix := by
  apply PauliWord.embed_matrix
  · exact placed_at j v hm
  · intro i outside
    exact placed_miss j v i fun d eq => outside ⟨d, eq.symm⟩

private theorem site_placed {N : ℕ} (j : Fin N) (a : Pauli) :
    Op.site a.matrix j = (placed j (![a] : PauliWord 1)).matrix := by
  apply congrArg Op.tensor
  funext i
  by_cases same : i = j
  · subst i
    have e := placed_at j (![a] : PauliWord 1) (show 1 ≤ N from j.pos) 0
    simpa [Chain.offset_zero] using congrArg Pauli.matrix e.symm
  · have off := placed_miss j (![a] : PauliWord 1) i (fun d => by fin_cases d; simpa using same)
    simp [Function.update_of_ne same, off, Pauli.matrix]

/-- Testing the commutator with one Pauli word is linear in its Hamiltonian. -/
private noncomputable def test {N : ℕ} (w : PauliWord N) (Q : Op (Fin 2) (Fin N)) :
    Op (Fin 2) (Fin N) →ₗ[ℂ] ℂ where
  toFun H := w.coeff (H * Q - Q * H)
  map_add' A B := by simp [add_mul, mul_add, add_sub_add_comm, PauliWord.coeff_add]
  map_smul' a A := by simp [← smul_sub, PauliWord.coeff_smul]

private theorem test_word {N : ℕ} (w v : PauliWord N) (Q : Op (Fin 2) (Fin N)) :
    test w Q v.matrix = w.response v Q := PauliWord.response_eq w v Q

/-- All Pauli coefficient equations on the original project Hamiltonian.
The two bond indices remain ordered, and no translation condition is imposed on Q. -/
theorem conservation_equation {N : ℕ} (hN : 2 ≤ N) (p : Parameters)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic p N) Q) (w : PauliWord N) :
    (∑ j : Fin N, ∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
      w.response (placed j (![axis a, axis b] : PauliWord 2)) Q) +
    (∑ a : Fin 3, (p.b a : ℂ) * ∑ j : Fin N,
      w.response (placed j (![axis a] : PauliWord 1)) Q) = 0 := by
  have zero : test w Q (hamiltonian .periodic p N) = 0 := by
    change w.coeff (_ - _) = 0
    rw [sub_eq_zero.mpr hc.eq, PauliWord.coeff_zero]
  unfold hamiltonian Chain.translationSum bondDensity at zero
  simp only [dite_eq_left hN, Boundary.starts, Op.embed_sum, Op.embed_smul,
    map_add, map_sum, map_smul, smul_eq_mul] at zero
  simpa only [embed_placed, site_placed, test_word] using zero

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
