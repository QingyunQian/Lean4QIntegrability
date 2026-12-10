module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.CanonicalRows
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Endpoints

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed (termResponse fieldWord field_phase)

/-- The all-Y interior and the test in which exactly one Y is replaced by Z. -/
def allY (m : ℕ) : PauliWord m := fun _ => .Y

def oneZ {m} (i : Fin m) : PauliWord m := Function.update (allY m) i .Z

def uniformCoeff {m} (A : ℂ) (w : PauliWord m) : ℂ := if w = allY m then A else 0

private theorem field_def {m} (i : Fin m) (a : Pauli) :
    placed i (![a] : PauliWord 1) = fieldWord i a := by
  funext j
  by_cases eq : j=i
  · subst j
    have e := placed_at i (![a] : PauliWord 1) (show 1 ≤ m from i.pos) 0
    simpa [fieldWord] using e
  · simp [fieldWord, eq, placed_miss i (![a] : PauliWord 1) j (fun t => by fin_cases t; simpa using eq)]

private theorem bond_zero {n} (i : Fin (n+1)) (j : Fin n) (a b : Pauli) (na : a ≠ .I) (nb : b ≠ .I)
    (A : ℂ) : termResponse (uniformCoeff A) (oneZ i) (placed j.castSucc (![a,b] : PauliWord 2)) = 0 := by
  let v : PauliWord (n+1) := placed j.castSucc (![a,b] : PauliWord 2)
  have different : PauliWord.combine (oneZ i) v ≠ allY (n+1) := by
    intro eq
    have at0 : v j.castSucc = a := by
      simpa [v] using placed_at j.castSucc (![a,b] : PauliWord 2) (by have := j.isLt; omega) 0
    have next : offset j.castSucc 1 = j.succ := Fin.ext (Nat.mod_eq_of_lt j.succ.isLt)
    have at1 : v j.succ = b := by
      simpa [v,next] using placed_at j.castSucc (![a,b] : PauliWord 2) (by have := j.isLt; omega) 1
    have intact (q : Fin (n+1)) (ne : q ≠ i) : v q = .I := by
      have atq := congrFun eq q
      simp only [PauliWord.combine, oneZ, Function.update_of_ne ne, allY] at atq
      cases h : v q <;> simp_all [Pauli.combine]
    by_cases same : j.castSucc=i
    · have off : j.succ ≠ i := by
        intro h; have e := congrArg Fin.val (h.trans same.symm); change j.val+1=j.val at e; omega
      exact nb (at1.symm.trans (intact _ off))
    · exact na (at0.symm.trans (intact _ same))
  change (_ - _) * uniformCoeff A (PauliWord.combine (oneZ i) v) = 0
  simp only [uniformCoeff, ite_eq_right different, mul_zero]

private theorem field_only {n} (i j : Fin (n+1)) (a : Pauli) (A : ℂ) :
    termResponse (uniformCoeff A) (oneZ i) (placed j (![a] : PauliWord 1)) =
      if j = i ∧ a = .X then (2*Complex.I)*A else 0 := by
  rw [field_def]
  by_cases eq : j = i
  · subst j
    have ph := field_phase (oneZ i) i a
    unfold termResponse
    rw [ph.1, ph.2]
    have hit : PauliWord.combine (oneZ i) (fieldWord i a) = allY (n+1) ↔ a=.X := by
      constructor
      · intro same
        have atI := congrFun same i
        simp only [PauliWord.combine, oneZ, Function.update_self, fieldWord, ite_true, allY] at atI
        cases a <;> simp_all [Pauli.combine]
      · rintro rfl
        funext q
        by_cases qi : q=i
        · subst q; simp [PauliWord.combine, oneZ, fieldWord, allY,Pauli.combine]
        · simp [PauliWord.combine, oneZ, fieldWord, allY, Function.update_of_ne qi, qi, Pauli.combine]
    by_cases ax : a = .X
    · subst a
      have atX := hit.mpr rfl
      have value : uniformCoeff A (PauliWord.combine (oneZ i) (fieldWord i .X)) = A := ite_eq_left atX
      rw [value]
      simp only [eq_self, true_and, ite_true, oneZ, Function.update_self, Pauli.phase]
      ring
    · have off := mt hit.mp ax
      simp only [uniformCoeff, ite_eq_right off, mul_zero, eq_self, ax, true_and, ite_false]
  · have miss : PauliWord.combine (oneZ i) (fieldWord j a) ≠ allY (n+1) := by
      intro same
      have e := congrFun same i
      simp [PauliWord.combine, oneZ, fieldWord, Ne.symm eq, allY,Pauli.combine] at e
    unfold termResponse
    simp only [uniformCoeff, ite_eq_right miss, mul_zero, eq, false_and, ite_false]

/-- Every exchange bond has zero response between the one-defect test and the
all-Y word. The transverse X field alone contributes at the defective site. -/
theorem oneZ_action {n} (c d s t g : ℝ) (A : ℂ) (i : Fin (n+1)) :
    action (canonical c d s t g) (uniformCoeff A) (oneZ i) = ((s*d : ℝ) : ℂ) * (2*Complex.I) * A := by
  have axes (a : Fin 3) : axis a ≠ .I := by fin_cases a <;> decide
  have field (a : Pauli) :
      (∑ j : Fin (n+1), termResponse (uniformCoeff A) (oneZ i) (placed j (![a] : PauliWord 1))) =
      if a=.X then (2*Complex.I)*A else 0 := by
    rw [Finset.sum_eq_single i]
    · simp [field_only]
    · intro j _ ne; simp [field_only,ne]
    · simp
  unfold action
  simp only [bond_zero i _ _ _ (axes _) (axes _) A, Finset.sum_const_zero, mul_zero, zero_add, field]
  simp [canonical, axis, Fin.sum_univ_three, mul_assoc]

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
