module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.InteriorEquation
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.ForwardShape

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed (termResponse)

abbrev EndpointTable (m : ℕ) := Pauli → PauliWord m → Pauli → ℂ

/-- The two endpoint bond responses and their common endpoint field. -/
noncomputable def L {n} (E : EndpointTable (n + 1)) (x y : Pauli) (w : PauliWord (n + 1)) (a b : Pauli) : ℂ :=
  (x.phase a * (w 0).phase b - a.phase x * b.phase (w 0)) *
    E (x.combine a) (Fin.cons ((w 0).combine b) (Fin.tail w)) y

noncomputable def R {n} (E : EndpointTable (n + 1)) (x y : Pauli) (w : PauliWord (n + 1)) (a b : Pauli) : ℂ :=
  ((w (Fin.last n)).phase a * y.phase b - a.phase (w (Fin.last n)) * b.phase y) *
    E x (Fin.snoc (Fin.init w) ((w (Fin.last n)).combine a)) (y.combine b)

noncomputable def F {m} (E : EndpointTable m) (x y : Pauli) (w : PauliWord m) (a : Pauli) : ℂ :=
  skew x a * E (x.combine a) w y + skew y a * E x w (y.combine a)

theorem canonical_row {N n} (size : 2 * (n + 3) + 3 ≤ N) (c d s t g : ℝ)
    (Q : Op (Fin 2) (Fin N)) (hc : Commute (hamiltonian .periodic (canonical c d s t g) N) Q)
    (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 3)) (pos : Fin N) (x y : Pauli)
    (hx : x ≠ .I) (hy : y ≠ .I) (w : PauliWord (n + 1)) :
    let E := fun a (u : PauliWord (n + 1)) b => entry Q pos a u b
    action (canonical c d s t g) (fun u => E x u y) w +
      ((d : ℂ) * (L E x y w .X .Z + R E x y w .X .Z) +
       (c : ℂ) * (L E x y w .Z .Z + R E x y w .Z .Z)) +
      (((s*d : ℝ) : ℂ) * F E x y w .X + ((-g : ℝ) : ℂ) * F E x y w .Y +
       ((s*c+t : ℝ) : ℂ) * F E x y w .Z) = 0 := by
  let : NeZero N := ⟨by omega⟩
  let before := pos - Fin.ofNat N 1
  have here : offset before 1 = pos := by simp [before, offset_eq_add]
  have z := open_equation (by omega : 2*(n + 3)+2 ≤ N) (canonical c d s t g) Q hc hQ before
    (frame x w y) (by simpa using hx) (by simpa using hy)
  change action _ (fun u => (placed (offset before 1) u).coeff Q) (frame x w y) = 0 at z
  rw [here, action_frame] at z
  simpa [canonical, axis, Fin.sum_univ_three, L, R, F, entry, skew, leftResponse, rightResponse] using z

theorem entry_left_I {N m} (Q : Op (Fin 2) (Fin N)) (pos : Fin N) (w : PauliWord m) (y : Pauli)
    (fits : m + 2 ≤ N) : entry Q pos .I w y = (placed (offset pos 1) (Fin.snoc w y)).coeff Q := by
  simp only [entry, frame, placed_cons_I pos (Fin.snoc w y) (Nat.succ_pos _) fits]

theorem entry_right_I {N m} (Q : Op (Fin 2) (Fin N)) (pos : Fin N) (w : PauliWord m) (x : Pauli)
    (fits : m + 2 ≤ N) : entry Q pos x w .I = (placed pos (Fin.cons x w)).coeff Q := by
  simp only [entry, frame_as_snoc, placed_snoc_I pos (Fin.cons x w) fits]

theorem action_zero {n} (p : Parameters) (w : PauliWord (n + 1)) :
    action p (fun _ => 0) w = 0 := by simp [action, termResponse]

theorem action_sub {n} (p : Parameters) (A B : PauliWord (n + 1) → ℂ) (w : PauliWord (n + 1)) :
    action p (fun u => A u - B u) w = action p A w - action p B w := by
  simp only [action, termResponse, mul_sub, Finset.sum_sub_distrib]
  abel

theorem action_smul {n} (p : Parameters) (z : ℂ) (A : PauliWord (n + 1) → ℂ) (w : PauliWord (n + 1)) :
    action p (fun u => z * A u) w = z * action p A w := by
  simp only [action, termResponse, mul_add, Finset.mul_sum]
  congr 1 <;> (repeat' (apply Finset.sum_congr rfl; intro i _)) <;> ring

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
