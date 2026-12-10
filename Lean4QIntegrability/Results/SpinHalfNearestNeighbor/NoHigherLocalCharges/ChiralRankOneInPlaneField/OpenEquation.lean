module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.WindowEquation

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed (termResponse termResponse_placed termResponse_zero)

/-- For a probe of maximal allowed range with strict endpoints, only the
open-segment Hamiltonian responds. Outside bonds would need an extra site
in the conserved operator. The coefficient table still belongs to the ring. -/
theorem open_equation {N n} (gap : 2 * (n + 2) + 2 ≤ N)
    (p : Parameters) (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic p N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2)) (start : Fin N) (w : PauliWord (n + 2))
    (hl : w 0 ≠ .I) (hr : w (Fin.last (n + 1)) ≠ .I) :
    let c := fun u => (placed (offset start 1) u).coeff Q
    (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) * ∑ i : Fin (n + 1),
      termResponse c w (placed i.castSucc (![axis a, axis b] : PauliWord 2))) +
    (∑ a : Fin 3, (p.b a : ℂ) * ∑ i : Fin (n + 2), termResponse c w (placed i (![axis a] : PauliWord 1))) = 0 := by
  let l : Fin (n + 4) := ⟨1,by omega⟩
  let r : Fin (n + 4) := ⟨n + 2,by omega⟩
  let e : Fin (n + 4) := Fin.last (n + 3)
  let W := placed l w
  let cc := fun u : PauliWord (n + 4) => (placed start u).coeff Q
  let c := fun u : PauliWord (n + 2) => (placed (offset start 1) u).coeff Q
  have fit : l.val + (n + 2) ≤ n + 4 := by change 1 + (n + 2) ≤ n + 4; omega
  have atZero : W 0 = .I := by rw [show W = placed l w by rfl, placed_on_interval _ _ fit]; simp [l]
  have atEdge : W e = .I := by
    rw [show W = placed l w by rfl, placed_on_interval _ _ fit]
    exact dite_eq_right (by change ¬(1 ≤ n + 3 ∧ n + 3 < 1 + (n + 2)); omega)
  have atLeft : W l ≠ .I := by
    simpa [W] using (placed_at l w (by omega) 0).symm ▸ hl
  have site (i : Fin (n + 2)) : offset l i.val = i.castSucc.succ := by
    apply Fin.ext
    change (1 + i.val) % (n + 4) = i.val + 1
    rw [Nat.mod_eq_of_lt (by have := i.isLt; omega)]
    omega
  have dr : (Fin.last (n + 1)).castSucc.succ = r := rfl
  have atRight : W r ≠ .I := by
    rw [← dr, ← site]
    change placed l w (offset l (Fin.last (n + 1)).val) ≠ .I
    rw [placed_at l w (by omega)]; exact hr
  have edgeNext : offset e 1 = 0 := Fin.ext (by simp [e,offset])
  have lastNext : offset r 1 = e := Fin.ext
    (show (n + 2 + 1) % (n + 4) = n + 3 from Nat.mod_eq_of_lt (by omega))
  have dist (u : PauliWord (n + 4)) (a b : Fin (n + 4)) (h : a.val + (n + 2) ≤ b.val)
      (left : u a ≠ .I) (right : u b ≠ .I) : cc u = 0 :=
    coeff_placed_zero hQ start u (by omega) (fun within => (Nat.not_lt.mpr h) (within a b left right))
  have move {k : ℕ} (d : Fin (n + 2)) (v : PauliWord k) (fits : d.val + k ≤ n + 2) :
      termResponse cc W (placed d.castSucc.succ v) = termResponse c w (placed d v) := by
    rw [← site, ← placed_nested l d v fits (by omega : n + 2 ≤ n + 4)]
    unfold W
    rw [termResponse_placed (by omega)]
    simp only [cc, c, placed_nested start l _ fit (by omega : n + 4 ≤ N), l]
  have zeroEdge {k : ℕ} (v : PauliWord k) (width : k ≤ 2) : termResponse cc W (placed e v) = 0 :=
    short_response_zero width cc W e v atEdge (edgeNext ▸ atZero)
  have endCondition (i : Fin (n + 4)) (h : i.val=0 ∨ i.val + 1=n + 4) : W i = .I := by
    rcases h with left | right
    · exact (Fin.ext left : i=0) ▸ atZero
    · have eq : i = e := Fin.ext (by change i.val = n + 3; omega)
      exact eq ▸ atEdge
  have input := window_equation (by omega : n + 4 < N) (by omega) p Q hc start W endCondition
  have fields (a : Pauli) :
      (∑ j : Fin (n + 4), termResponse cc W (placed j (![a] : PauliWord 1))) =
      ∑ i : Fin (n + 2), termResponse c w (placed i (![a] : PauliWord 1)) := by
    have empty : termResponse cc W (placed 0 (![a] : PauliWord 1)) = 0 := by
      apply termResponse_zero
      intro i
      by_cases z : i=0
      · exact Or.inl (z ▸ atZero)
      · exact Or.inr (placed_miss _ _ _ (fun t => by fin_cases t; simpa using z))
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, empty, zero_add]
    change _ + termResponse cc W (placed e (![a] : PauliWord 1)) = _
    rw [zeroEdge _ (by decide), add_zero]
    apply Finset.sum_congr rfl
    intro i _
    exact move i _ (by have := i.isLt; omega)
  have bonds (a b : Pauli) (na : a ≠ .I) (nb : b ≠ .I) :
      (∑ j : Fin (n + 4), termResponse cc W (placed j (![a, b] : PauliWord 2))) =
      ∑ i : Fin (n + 1), termResponse c w (placed i.castSucc (![a, b] : PauliWord 2)) := by
    let v : PauliWord 2 := ![a, b]
    have firstR : placed 0 v r = .I := by
      rw [placed_on_interval _ _ (by simp)]
      exact dite_eq_right (by change ¬(0 ≤ n + 2 ∧ n + 2 < 0 + 2); omega)
    have first0 : placed (0 : Fin (n + 4)) v 0 = a := by
      simpa [v] using placed_at (0 : Fin (n + 4)) v (by omega) 0
    have first : termResponse cc W (placed 0 v) = 0 := by
      have vanish := dist (W.combine (placed 0 v)) 0 r (by change 0 + (n + 2) ≤ n + 2; omega)
        (by simpa [PauliWord.combine, atZero, first0, Pauli.combine] using na)
        (by simpa [PauliWord.combine, firstR, Pauli.combine_eq_I] using atRight)
      simp only [termResponse, vanish, mul_zero]
    have lastL : placed r v l = .I := by
      rw [placed_on_interval _ _ (by change n + 2 + 2 ≤ n + 4; omega)]
      exact dite_eq_right (by change ¬(n + 2 ≤ 1 ∧ 1 < n + 2 + 2); omega)
    have lastE : placed r v e = b := by simpa [lastNext,v] using placed_at r v (by omega) 1
    have last : termResponse cc W (placed r v) = 0 := by
      have vanish := dist (W.combine (placed r v)) l e (by change 1 + (n + 2) ≤ n + 3; omega)
        (by simpa [PauliWord.combine, lastL, Pauli.combine_eq_I] using atLeft)
        (by simpa [PauliWord.combine, atEdge, lastE, Pauli.combine] using nb)
      simp only [termResponse, vanish, mul_zero]
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc, first, zero_add]
    change _ + termResponse cc W (placed e v) = _
    rw [zeroEdge _ (by decide), add_zero, Fin.sum_univ_castSucc, dr, last, add_zero]
    apply Finset.sum_congr rfl
    intro i _
    exact move i.castSucc _ (by have := i.isLt; change i.val + 2 ≤ n + 2; omega)
  have ax (a : Fin 3) : axis a ≠ .I := by fin_cases a <;> decide
  change (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
    ∑ d : Fin (n + 4), termResponse cc W (placed d (![axis a, axis b] : PauliWord 2))) +
    (∑ a : Fin 3, (p.b a : ℂ) * ∑ d : Fin (n + 4), termResponse cc W (placed d (![axis a] : PauliWord 1))) = 0 at input
  simpa only [fields, bonds _ _ (ax _) (ax _)] using input

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
