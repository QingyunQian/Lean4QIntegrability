module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Commutator
public import Lean4QIntegrability.Knowledge.Pauli.Window

/-! The mixed-field Ising Hamiltonian in fixed axes is not a sum of one-site terms: on a ring
of at least three sites its Pauli expansion contains the two-site string `Z_j Z_{j+1}` with
coefficient `-J`. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed

open Chain (offset)

theorem offset_one_ne {N} (hN : 2 ≤ N) (j : Fin N) : offset j 1 ≠ j := by
  intro h
  have e : offset j 1 = offset j 0 := by rw [h, Chain.offset_zero]
  exact one_ne_zero ((offset_injective j (by omega) (by omega)).mp e)

theorem bondWord_start {N} (hN : 2 ≤ N) (j : Fin N) : bondWord j j = .Z := by
  simp [bondWord, (offset_one_ne hN j).symm]

theorem bondWord_next {N} (hN : 2 ≤ N) (j : Fin N) : bondWord j (offset j 1) = .Z := by
  simp [bondWord, offset_one_ne hN j]

theorem bondWord_eq_Z {N} {j i : Fin N} (h : bondWord j i = .Z) : i = j ∨ i = offset j 1 := by
  by_contra none
  push Not at none
  simp [bondWord, none.1, none.2] at h

/-- Distinct bonds of a ring of at least three sites give distinct strings. -/
theorem bondWord_injective {N} (hN : 3 ≤ N) {j l : Fin N} (h : bondWord j = bondWord l) :
    l = j := by
  have first : l = j ∨ l = offset j 1 :=
    bondWord_eq_Z (by rw [h]; exact bondWord_start (by omega) l)
  have second : offset l 1 = j ∨ offset l 1 = offset j 1 :=
    bondWord_eq_Z (by rw [h]; exact bondWord_next (by omega) l)
  rcases first with e | e
  · exact e
  rcases second with e' | e'
  · rw [e, offset_add] at e'
    have back : offset j (1 + 1) = offset j 0 := by rw [e', Chain.offset_zero]
    have two := (offset_injective j (by omega) (by omega)).mp back
    omega
  · exact (offset_start_injective 1 l j).mp e'

theorem bondWord_ne_fieldWord {N} (hN : 2 ≤ N) (j l : Fin N) (a : Pauli) :
    bondWord j ≠ fieldWord l a := by
  intro h
  have at_start : j = l := by
    by_contra ne
    have e := congrFun h j
    rw [bondWord_start hN] at e
    simp [fieldWord, ne] at e
  have at_next : offset j 1 = l := by
    by_contra ne
    have e := congrFun h (offset j 1)
    rw [bondWord_next hN] at e
    simp [fieldWord, ne] at e
  exact offset_one_ne hN j (at_next.trans at_start.symm)

theorem bondWord_not_within_one {N} (hN : 2 ≤ N) (j : Fin N) : ¬ (bondWord j).Within 1 := by
  rintro (allId | ⟨start, inside⟩)
  · have e := allId j
    rw [bondWord_start hN] at e
    exact Pauli.noConfusion e
  · obtain ⟨d, hd, e⟩ := inside j (by rw [bondWord_start hN]; exact fun e => Pauli.noConfusion e)
    obtain ⟨d', hd', e'⟩ :=
      inside (offset j 1) (by rw [bondWord_next hN]; exact fun e => Pauli.noConfusion e)
    obtain rfl : d = 0 := by omega
    obtain rfl : d' = 0 := by omega
    exact offset_one_ne hN j (e'.trans e.symm)

/-- The coefficient of one bond string in the Hamiltonian is the exchange coupling. -/
theorem coeff_bond_axisHamiltonian {N} (hN : 3 ≤ N) (q : AxisParameters) (j : Fin N) :
    (bondWord j).coeff (axisHamiltonian .periodic q N) = -(q.J : ℂ) := by
  classical
  have field (l : Fin N) (a : Pauli) : bondWord j ≠ fieldWord l a :=
    bondWord_ne_fieldWord (by omega) j l a
  rw [hamiltonian_eq_sum, PauliWord.coeff_sum, Finset.sum_eq_single j]
  · simp only [interaction, PauliWord.coeff_add, PauliWord.coeff_smul, PauliWord.coeff_matrix,
      field, ↓reduceIte, mul_one, mul_zero, add_zero]
  · intro l _ ne
    have other : bondWord j ≠ bondWord l := fun h => ne (bondWord_injective hN h)
    simp only [interaction, PauliWord.coeff_add, PauliWord.coeff_smul, PauliWord.coeff_matrix,
      field, other, ↓reduceIte, mul_zero, add_zero]
  · intro h
    exact (h (Finset.mem_univ j)).elim

/-- With a nonzero exchange coupling the interaction range is not one. -/
theorem axisHamiltonian_not_range_one {N} (hN : 3 ≤ N) {q : AxisParameters} (hJ : q.J ≠ 0) :
    axisHamiltonian .periodic q N ∉ Chain.rangeLE (Fin 2) .periodic N 1 := by
  intro h
  have zero := PauliWord.coeff_eq_zero_of_not_within h (bondWord (⟨0, by omega⟩ : Fin N))
    (bondWord_not_within_one (by omega) _)
  rw [coeff_bond_axisHamiltonian hN, neg_eq_zero] at zero
  exact hJ (Complex.ofReal_eq_zero.mp zero)

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed
