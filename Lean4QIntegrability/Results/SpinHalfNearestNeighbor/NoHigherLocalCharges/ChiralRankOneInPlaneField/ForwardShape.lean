module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.EndpointShape
import Mathlib.Tactic.LinearCombination

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)

/-- The directed XZ coefficient propagates only along the all-Y word. -/
theorem forward_transfer {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ) (hd : d ≠ 0)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3)) (pos : Fin N)
    (y z : Pauli) (mid : PauliWord n) :
    (if y = .Y then entry Q (offset pos 1) .X (Fin.snoc mid z) .Z else 0) =
    (if z = .Y then entry Q pos .X (Fin.cons y mid) .Z else 0) := by
  have row := rank_one_transfer size c d s t g Q hc hQ pos 0 2 y z mid
  change (d : ℂ) * skew y .Z * entry Q (offset pos 1) (y.combine .Z) (Fin.snoc mid z) .Z +
    ((d : ℂ) * skew z .X * entry Q pos .X (Fin.cons y mid) (z.combine .X) +
     (c : ℂ) * skew z .Z * entry Q pos .X (Fin.cons y mid) (z.combine .Z)) = 0 at row
  have yz : entry Q (offset pos 1) .Y (Fin.snoc mid z) .Z = 0 := (endpoint_shape size c d s t g hd Q hc hQ (offset pos 1) (Fin.snoc mid z)).yz
  have front := endpoint_shape size c d s t g hd Q hc hQ pos (Fin.cons y mid)
  have xx : entry Q pos .X (Fin.cons y mid) .X = 0 := front.xx
  have xy : entry Q pos .X (Fin.cons y mid) .Y = 0 := front.xy
  have nz : (d : ℂ) * (2 * Complex.I) ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hd) (by norm_num)
  apply (mul_left_injective₀ nz)
  cases y <;> cases z <;>
    simp only [skew, Pauli.phase, Pauli.combine, eq_self, ↓reduceIte, reduceCtorEq, xx, xy, yz,
      zero_mul, mul_zero, sub_self, zero_add, add_zero] at row ⊢ <;>
    linear_combination row

private def swap : Pauli → Pauli
  | .X => .Y
  | .Y => .X
  | p => p

private theorem swap_cons {n} (p : Pauli) (w : PauliWord n) :
    swap ∘ (Fin.cons p w) = Fin.cons (swap p) (swap ∘ w) := by
  funext i; refine Fin.cases ?_ (fun _ => ?_) i <;> simp

private theorem swap_snoc {n} (p : Pauli) (w : PauliWord n) :
    swap ∘ (Fin.snoc w p) = Fin.snoc (swap ∘ w) (swap p) := by
  funext i; refine Fin.lastCases ?_ (fun _ => ?_) i <;> simp

private theorem swap_swap {n} (w : PauliWord n) : swap ∘ (swap ∘ w) = w := by
  funext i; cases h : w i <;> simp [Function.comp_def,h,swap]

/-- At every start the forward coefficient is zero off the all-Y word and
has one common amplitude on it. Arbitrary site-dependent charges are covered. -/
theorem forward_shape {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ) (hd : d ≠ 0)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3)) (ref pos : Fin N) (w : PauliWord (n + 1)) :
    entry Q pos .X w .Z = if w = (fun _ => .Y) then entry Q ref .X (fun _ : Fin (n + 1) => .Y) .Z else 0 := by
  classical
  let F (i : Fin N) (xs : PauliWord (n + 1)) := entry Q i .X (swap ∘ xs) .Z
  have step (i : Fin N) (xs : PauliWord n) :
      F i (Fin.cons .X xs) = F (offset i 1) (Fin.snoc xs .X) := by
    simpa [F, swap_cons, swap_snoc, swap] using (forward_transfer size c d s t g hd Q hc hQ i .Y .Y (swap ∘ xs)).symm
  have head_zero (i : Fin N) (xs : PauliWord (n + 1)) (h : xs 0 ≠ .X) : F i xs = 0 := by
    have ne : swap (xs 0) ≠ .Y := by cases e : xs 0 <;> simp_all [swap]
    have eq := forward_transfer size c d s t g hd Q hc hQ i (swap (xs 0)) .Y (swap ∘ Fin.tail xs)
    have form : Fin.cons (swap (xs 0)) (swap ∘ Fin.tail xs) = swap ∘ xs := by
      rw [← swap_cons, Fin.cons_self_tail]
    simpa [F, ne, form] using eq.symm
  by_cases allY : w = fun _ => .Y
  · rw [ite_eq_left allY, allY]
    exact rotation_constant F step pos ref
  · rw [ite_eq_right allY]
    obtain ⟨i, diff⟩ := Function.ne_iff.mp allY
    have nx : (swap ∘ w) i ≠ .X := by cases e : w i <;> simp_all [swap]
    simpa only [F, swap_swap] using rotation_nonX F head_zero step pos (swap ∘ w) i nx

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
