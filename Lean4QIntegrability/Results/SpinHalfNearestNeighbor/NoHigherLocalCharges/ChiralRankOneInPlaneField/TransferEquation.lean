module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.EndpointResponse

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed (termResponse)

/-- Coefficient at a specified starting site and with two specified endpoint letters. -/
noncomputable def entry {N m} (Q : Op (Fin 2) (Fin N)) (s : Fin N)
    (x : Pauli) (middle : PauliWord m) (y : Pauli) : ℂ :=
  (placed s (frame x middle y)).coeff Q

/-- Single-site normalized commutator phase before division by `2i`. -/
def skew (x a : Pauli) : ℂ := x.phase a - a.phase x

private theorem axis_ne_I (a : Fin 3) : axis a ≠ .I := by fin_cases a <;> decide
private theorem axis_inj (a b : Fin 3) : axis a = axis b ↔ a = b := by fin_cases a <;> fin_cases b <;> decide

/-- Explicit highest-span transfer system. The end letters select one row or
one column of the exchange tensor. The two interior test letters and the
entire middle word, including its identity letters, are arbitrary. -/
theorem transfer_equation {N n} (size : 2 * (n + 3) + 3 ≤ N)
    (p : Parameters) (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic p N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3)) (s : Fin N)
    (i j : Fin 3) (y z : Pauli) (mid : PauliWord n) :
    (∑ b : Fin 3, (p.J i b : ℂ) * skew y (axis b) *
      entry Q (offset s 1) (y.combine (axis b)) (Fin.snoc mid z) (axis j)) +
    (∑ a : Fin 3, (p.J a j : ℂ) * skew z (axis a) *
      entry Q s (axis i) (Fin.cons y mid) (z.combine (axis a))) = 0 := by
  let : NeZero N := ⟨by omega⟩
  let before := s - Fin.ofNat N 1
  have here : offset before 1 = s := by simp [before, offset_eq_add]
  let afterMiddle : PauliWord (n + 2) := Fin.snoc (Fin.snoc mid z) (axis j)
  let beforeMiddle : PauliWord (n + 2) := Fin.cons (axis i) (Fin.cons y mid)
  let w : PauliWord (n + 4) := Fin.cons (axis i) (Fin.cons y afterMiddle)
  have wRight : w = Fin.snoc (Fin.snoc beforeMiddle z) (axis j) := by
    simp only [w, beforeMiddle, afterMiddle, Fin.cons_snoc_eq_snoc_cons]
  have first : w 0 ≠ .I := by simp [w, axis_ne_I]
  have last : w (Fin.last (n + 3)) ≠ .I := by rw [wRight, Fin.snoc_last]; exact axis_ne_I _
  have row := endpoint_equation size p Q hc hQ before w first last
  simp only [here] at row
  let c := fun u : PauliWord (n + 4) => (placed s u).coeff Q
  let left (b : Fin 3) := skew y (axis b) *
    entry Q (offset s 1) (y.combine (axis b)) (Fin.snoc mid z) (axis j)
  let right (a : Fin 3) := skew z (axis a) *
    entry Q s (axis i) (Fin.cons y mid) (z.combine (axis a))
  have L (a b : Fin 3) :
      termResponse c w (placed 0 (![axis a, axis b] : PauliWord 2)) =
        if a=i then left b else 0 := by
    have e := response_left (n := n + 1) (by omega) Q hQ s (axis a) (axis b) (axis i) y afterMiddle
      (by simp [afterMiddle, axis_ne_I])
    simpa only [c, w, left, skew, entry, frame, afterMiddle, axis_inj] using e
  have R (a b : Fin 3) :
      termResponse c w (placed (Fin.last (n + 2)).castSucc (![axis a, axis b] : PauliWord 2)) =
        if b=j then right a else 0 := by
    have e := response_right (n := n + 1) (by omega) Q hQ s (axis a) (axis b) z (axis j) beforeMiddle
      (by simp [beforeMiddle, axis_ne_I])
    rw [wRight]
    simpa only [c, right, skew, entry, frame_as_snoc, beforeMiddle, axis_inj] using e
  change (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
    (termResponse c w (placed 0 (![axis a, axis b] : PauliWord 2)) +
     termResponse c w (placed (Fin.last (n + 2)).castSucc (![axis a, axis b] : PauliWord 2)))) = 0 at row
  simp only [L, R, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero] at row
  simpa [Finset.sum_ite_irrel, left, right, ← mul_assoc] using row

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
