module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.HighestEquation
public import Lean4QIntegrability.Knowledge.Pauli.FramedWord

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed (termResponse termResponse_placed)

/-- Highest-span equation in coordinates of the unpadded test word. Its
two interacting bonds start at the first and penultimate sites. -/
theorem endpoint_equation {N n} (hN : 2 * (n + 2) + 3 ≤ N)
    (p : Parameters) (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic p N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2)) (start : Fin N) (w : PauliWord (n + 3))
    (hl : w 0 ≠ .I) (hr : w (Fin.last (n + 2)) ≠ .I) :
    let c := fun u => (placed (offset start 1) u).coeff Q
    ∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
      (termResponse c w (placed 0 (![axis a, axis b] : PauliWord 2)) +
       termResponse c w (placed (Fin.last (n + 1)).castSucc (![axis a, axis b] : PauliWord 2))) = 0 := by
  let l : Fin (n + 5) := ⟨1,by omega⟩
  let pred : Fin (n + 5) := ⟨n + 2,by omega⟩
  let r : Fin (n + 5) := ⟨n + 3,by omega⟩
  let t : Fin (n + 3) := (Fin.last (n + 1)).castSucc
  have fit : l.val + (n + 3) ≤ n + 5 := by change 1 + (n + 3) ≤ n + 5; omega
  have hshift (d : Fin (n + 3)) : (offset l d.val).val = 1 + d.val := by
    change (1 + d.val) % (n + 5) = 1 + d.val
    exact Nat.mod_eq_of_lt (by have := d.isLt; omega)
  have incl : ∀ i, placed l w i ≠ .I → l.val ≤ i.val ∧ i.val ≤ r.val := by
    intro i active
    rw [placed_on_interval l w fit] at active
    split at active
    · rename_i h
      have upper : i.val < 1 + (n + 3) := h.2
      exact ⟨h.1, by change i.val ≤ n + 3; omega⟩
    · exact (active rfl).elim
  have left : placed l w l ≠ .I := by
    simpa using (placed_at l w (by omega) 0).symm ▸ hl
  have e : r = offset l (Fin.last (n + 2)).val := Fin.ext (by rw [hshift]; dsimp [r]; omega)
  have right : placed l w r ≠ .I := by rwa [e, placed_at l w (by omega)]
  have row := highest_equation (by omega : n + 5 + (n + 2) ≤ N) (by omega) p Q hc hQ start
    (placed l w) l pred r (by change 1 + (n + 2) = n + 3; omega) (by rfl)
    left right incl (by change 0 < 1; decide) (by change n + 3 + 1 < n + 5; omega)
  let c := fun u : PauliWord (n + 3) => (placed (offset start 1) u).coeff Q
  have move (d : Fin (n + 3)) (hd : d.val + 2 ≤ n + 3) (v : PauliWord 2) :
      termResponse (fun u => (placed start u).coeff Q) (placed l w) (placed (offset l d.val) v) =
      termResponse c w (placed d v) := by
    rw [← placed_nested l d v hd (by omega : n + 3 ≤ n + 5), termResponse_placed (by omega)]
    simp only [c, placed_nested start l _ fit (by omega : n + 5 ≤ N), l]
  have atLeft (v : PauliWord 2) := move 0 (by simp) v
  have atRight (v : PauliWord 2) := move t (by dsimp [t]; omega) v
  have rp : offset l t.val = pred := Fin.ext (by rw [hshift]; dsimp [t,pred]; omega)
  simp only [Fin.val_zero, Chain.offset_zero] at atLeft
  rw [rp] at atRight
  simpa only [atLeft, atRight] using row

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
