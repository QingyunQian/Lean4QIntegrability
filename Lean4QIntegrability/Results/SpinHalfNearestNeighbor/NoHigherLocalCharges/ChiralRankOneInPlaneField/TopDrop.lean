module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.ForwardElimination
import Lean4QIntegrability.Knowledge.Pauli.RangeReduction

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

/-- After the reverse endpoint coefficient vanishes, the endpoint table and the forward
single-defect equations eliminate every word of maximal range, at each starting site. -/
theorem drop_of_reverse_zero {N n : ℕ} (size : 2 * (n + 3) + 3 ≤ N)
    (c d s t g : ℝ) (hd : d ≠ 0) (hs : s ≠ 0) (Q : Op (Fin 2) (Fin N))
    (charge : Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic (canonical c d s t g) N) Q)
    (reverse : ∀ (pos : Fin N) (w : PauliWord (n + 1)), entry Q pos .Z w .X = 0) :
    Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2) := by
  apply reduce_of_top_zero (by omega) charge.1
  intro pos v left right
  let w := Fin.init (Fin.tail v)
  have last : Fin.tail v (Fin.last (n + 1)) = v (Fin.last (n + 2)) := rfl
  have framed : frame (v 0) w (v (Fin.last (n + 2))) = v := by
    unfold frame w
    rw [← last, Fin.snoc_init_self, Fin.cons_self_tail]
  have zero (x z : Pauli) (hx : x ≠ .I) (hz : z ≠ .I) : entry Q pos x w z = 0 := by
    have H := endpoint_shape size c d s t g hd Q charge.2 charge.1 pos w
    have f := forward_zero size c d s t g hd hs Q charge.2 charge.1 pos w
    have r := reverse pos w
    have zz := H.zz
    simp only [f, r, add_zero, mul_zero] at zz
    have zz' := (mul_eq_zero.mp zz).resolve_left (Complex.ofReal_ne_zero.mpr hd)
    cases x <;> cases z <;> try first | exact (hx rfl).elim | exact (hz rfl).elim
    · exact H.xx
    · exact H.xy
    · exact f
    · exact H.yx
    · exact H.yy
    · exact H.yz
    · exact r
    · exact H.zy
    · exact zz'
  have e := zero _ _ left right
  simpa only [entry, framed] using e

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
