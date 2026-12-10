module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.LetterRows

/-! A full-range probe with one forbidden letter. Only the field at that site
can remove the defect. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Chain (offset)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis hamiltonian)

/-- Testing a forbidden highest-range letter leaves its own field and the
two boundary bonds. The field at any other site preserves the forbidden
letter, and a nonzero on-site bracket preserves nonidentity endpoints. -/
theorem one_defect_row {N n} (hN : 2 * (n + 3) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic p N) Q)
    (s : Fin N) (v : PauliWord (n + 3)) (full : ∀ i, v i ≠ .I) (mark : Fin (n + 3))
    (gap : ∀ u : PauliWord (n + 3), u 0 ≠ .I → u (Fin.last (n + 2)) ≠ .I →
      (∃ i, u i = .I) → (placed s u).coeff Q = 0)
    (wrong : ∀ u : PauliWord (n + 3), u 0 ≠ .I → u (Fin.last (n + 2)) ≠ .I →
      u mark = v mark → (placed s u).coeff Q = 0) :
    (∑ a, ∑ b, (p.J a b : ℂ) * ((placed s v).response (placed s ![axis a, axis b]) Q +
      (placed s v).response (placed (offset s (n + 1)) ![axis a, axis b]) Q)) +
    (∑ a, (p.b a : ℂ) * (placed s v).response (placed (offset s mark.val) ![axis a]) Q) = 0 := by
  have room : n + 3 ≤ N := by omega
  have trim (a : Fin 3) : (∑ d : Fin (n + 3),
      (placed s v).response (placed (offset s d.val) ![axis a]) Q) =
      (placed s v).response (placed (offset s mark.val) ![axis a]) Q := by
    refine Finset.sum_eq_single mark (fun d _ ne => ?_) (by simp)
    rw [field_response, placed_at s v room d]
    by_cases hz : (v d).phase (axis a) - (axis a).phase (v d) = 0
    · rw [hz, zero_mul]
    let u := v.combine (placed d ![axis a])
    have keep (i : Fin (n + 3)) (hi : i ≠ d) : u i = v i := by
      change (v i).combine (placed d ![axis a] i) = v i
      rw [one_site_letters, ite_eq_right hi]
      cases v i <;> rfl
    have nonI (i : Fin (n + 3)) : u i ≠ .I := by
      by_cases h : i = d
      · subst i
        change (v d).combine (placed d ![axis a] d) ≠ .I
        rw [one_site_letters, ite_eq_left rfl]
        exact field_input_nonidentity _ _ hz
      · rw [keep i h]; exact full i
    have z := wrong u (nonI _) (nonI _) (keep mark ne.symm)
    rw [← placed_nested s d (![axis a] : PauliWord 1) (by have := d.isLt; omega) room,
      placed_combine, z, mul_zero]
  simpa only [trim] using maximal_end_row hN p hQ s v full gap

private theorem same_phase (p : Pauli) : p.phase p = 1 := by cases p <;> rfl
private theorem same_combine (p : Pauli) : p.combine p = .I := by cases p <;> rfl
private theorem cross_ne_I (p q : Pauli) (hp : p ≠ q) : p.combine q ≠ .I := by
  cases p <;> cases q <;> simp_all [Pauli.combine]

/-- At the left boundary a nonzero response can shorten a full probe only
when its first letter equals the first exchange letter. If they differ, the
other letters must match, creating an interior identity. -/
theorem trimmed_left_list {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (x y a b : Pauli)
    (xs : List Pauli) (fits : xs.length + 2 ≤ N) (hx : x ≠ .I) (hy : y ≠ .I)
    (ha : a ≠ .I) (hb : b ≠ .I) (gap : ∀ u ≠ Pauli.I, listCoeff Q s (u :: .I :: xs) = 0) :
    (placedList s (x :: y :: xs)).response (placed s ![a,b]) Q =
      if a = x then (y.phase b - b.phase y) * listCoeff Q (offset s 1) (y.combine b :: xs)
      else 0 := by
  rw [left_list_response (by omega)]
  by_cases eq : a = x
  · subst a
    simp [bondFactor, same_phase, same_combine, listCoeff_cons_I Q s (y.combine b :: xs) fits]
  rw [ite_eq_right eq]
  by_cases z : bondFactor x y a b = 0
  · simp [z]
  obtain (h | ⟨_, hyb⟩) := match_of_bondFactor_ne_zero hx hy ha hb z
  · exact (eq h.1.symm).elim
  · rw [hyb, same_combine, gap _ (cross_ne_I _ _ (Ne.symm eq)), mul_zero]

/-- The right boundary shortens the probe at its original start. -/
theorem trimmed_right_list {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (x y a b : Pauli)
    (xs : List Pauli) (fits : xs.length + 2 ≤ N) (hx : x ≠ .I) (hy : y ≠ .I)
    (ha : a ≠ .I) (hb : b ≠ .I) (gap : ∀ u ≠ Pauli.I, listCoeff Q s (xs ++ [.I, u]) = 0) :
    (placedList s (xs ++ [x,y])).response (placed (offset s xs.length) ![a,b]) Q =
      if b = y then (x.phase a - a.phase x) * listCoeff Q s (xs ++ [x.combine a])
      else 0 := by
  rw [right_list_response Q s x y a b xs fits]
  by_cases eq : b = y
  · subst b
    rw [ite_eq_left rfl, same_combine]
    rw [show xs ++ [x.combine a, .I] = (xs ++ [x.combine a]) ++ [.I] by simp]
    rw [listCoeff_snoc_I]
    simp [bondFactor, same_phase]
  rw [ite_eq_right eq]
  by_cases z : bondFactor x y a b = 0
  · simp [z]
  obtain (⟨hxa, _⟩ | h) := match_of_bondFactor_ne_zero hx hy ha hb z
  · rw [hxa, same_combine, gap _ (cross_ne_I _ _ (Ne.symm eq)), mul_zero]
  · exact (eq h.2.symm).elim

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
