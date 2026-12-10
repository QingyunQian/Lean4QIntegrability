module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.MarkedWindow
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.TopShape
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.Elimination

/-! The two endpoint and single-interior-letter projections in the field frame. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Chain (offset)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis hamiltonian)

def plane : Fin 2 → Pauli := ![.X, .Y]
def zRun (n : ℕ) := List.replicate n Pauli.Z
def epsilon : Block := !![0, 1; -1, 0]
def selectY : Block := !![0, 0; 0, 1]

@[simp] theorem zRun_length (n : ℕ) : (zRun n).length = n := by simp [zRun]
theorem zRun_cons (n : ℕ) : zRun (n + 1) = .Z :: zRun n := List.replicate_succ
theorem zRun_snoc (n : ℕ) : zRun (n + 1) = zRun n ++ [.Z] := List.replicate_succ'
private theorem run_rotate (n : ℕ) (b : Pauli) :
    .Z :: (zRun n ++ [b]) = zRun n ++ [.Z, b] := calc
  _ = (Pauli.Z :: zRun n) ++ [b] := rfl
  _ = (zRun n ++ [.Z]) ++ [b] := congrArg (· ++ [b]) ((zRun_cons n).symm.trans (zRun_snoc n))
  _ = _ := by simp

theorem plane_ne_I (a : Fin 2) : plane a ≠ .I := by fin_cases a <;> decide

noncomputable def topBlock {N} (Q : Op (Fin 2) (Fin N)) (n : ℕ) (s : Fin N) : Block :=
  fun a b => listCoeff Q s (plane a :: (zRun (n + 1) ++ [plane b]))

noncomputable def leftStub {N} (Q : Op (Fin 2) (Fin N)) (n : ℕ) (s : Fin N) : Block :=
  fun a b => if a = 1 then -listCoeff Q s (zRun (n + 1) ++ [plane b]) else 0

noncomputable def rightStub {N} (Q : Op (Fin 2) (Fin N)) (n : ℕ) (s : Fin N) : Block :=
  fun a b => if b = 1 then -listCoeff Q s (plane a :: zRun (n + 1)) else 0

noncomputable def midBlock {N} (Q : Op (Fin 2) (Fin N)) (i j : ℕ) (s : Fin N) : Block :=
  fun a b => listCoeff Q s (plane a :: (zRun i ++ .Y :: (zRun j ++ [plane b])))

private theorem canonical_sum (p : Parameters) (B : Block) (ex : p.J.map Complex.ofReal = padPlane B)
    (F : Pauli → Pauli → ℂ) : (∑ a, ∑ b, (p.J a b : ℂ) * F (axis a) (axis b)) =
    ∑ a, ∑ b, B a b * F (plane a) (plane b) := by
  have entry (a b) : (p.J a b : ℂ) = padPlane B a b := congrFun (congrFun ex a) b
  simp [entry, padPlane, Fin.sum_univ_three, Fin.sum_univ_two, axis, plane]

private theorem canonical_field (p : Parameters) (hy : p.b 1 = 0) (F : Pauli → ℂ) :
    (∑ a, (p.b a : ℂ) * F (axis a)) = (p.b 0 : ℂ) * F .X + (p.b 2 : ℂ) * F .Z := by
  simp [Fin.sum_univ_three, hy, axis]

theorem canonical_marked_row {N n} (hN : 2 * (n + 3) ≤ N) (p : Parameters) (B : Block)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic p N) Q)
    (s : Fin N) (shape : TopShapeAt Q n s) (x l r y mark : Pauli) (tail head pre post : List Pauli)
    (ltail : tail.length = n) (lhead : head.length = n)
    (eqright : x :: l :: (tail ++ [y]) = (x :: head) ++ [r, y])
    (eqmark : x :: l :: (tail ++ [y]) = pre ++ mark :: post)
    (full : ∀ a ∈ x :: l :: (tail ++ [y]), a ≠ .I)
    (bad : ¬ Allowed (n + 3) pre.length mark) :
    let bond (a b : Pauli) :=
      (if a = x then (l.phase b - b.phase l) *
        listCoeff Q (offset s 1) (l.combine b :: (tail ++ [y])) else 0) +
      (if b = y then (r.phase a - a.phase r) *
        listCoeff Q s ((x :: head) ++ [r.combine a]) else 0)
    let field (a : Pauli) := (mark.phase a - a.phase mark) *
      listCoeff Q s (pre ++ mark.combine a :: post)
    (∑ a, ∑ b, B a b * bond (plane a) (plane b)) +
      ((p.b 0 : ℂ) * field .X + (p.b 2 : ℂ) * field .Z) = 0 := by
  intro bond field
  rw [← canonical_sum p B ex bond, ← canonical_field p hy field]
  exact marked_window_row hN p hQ s shape _ _ _ _ _ _ _ _ _ ltail lhead eqright eqmark full bad

private theorem i_factor : (2 * Complex.I : ℂ) ≠ 0 := mul_ne_zero (by norm_num) Complex.I_ne_zero

/-- Probe with all letters Z except for the right endpoint. -/
theorem first_endpoint_row {N n} (hN : 2 * (n + 3) ≤ N) (p : Parameters) (B : Block)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic p N) Q)
    (s : Fin N) (shape : TopShapeAt Q n s) :
    leftStub Q n s * (epsilon * B) = -((p.b 0 : ℂ) • (selectY * topBlock Q n s)) := by
  have probe (b : Fin 2) := canonical_marked_row hN p B ex hy hQ s shape .Z .Z .Z (plane b) .Z
    (zRun n) (zRun n) [] (zRun (n + 1) ++ [plane b]) (zRun_length _) (zRun_length _)
    (by simpa [List.append_assoc] using congrArg (fun m => Pauli.Z :: (m ++ [plane b]))
          ((zRun_cons n).symm.trans (zRun_snoc n)))
    (by simp [zRun_cons])
    (by
      intro c hc
      have hb := plane_ne_I b
      simp [zRun] at hc
      aesop)
    (by simp [Allowed])
  ext a b
  have row := probe b
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left i_factor
  fin_cases a <;> fin_cases b <;>
    simp [-mul_eq_zero, Fin.sum_univ_two, plane, Pauli.phase, Pauli.combine, leftStub, epsilon, selectY,
      topBlock, Matrix.mul_apply, Matrix.vecMul, dotProduct, zRun_cons] at row ⊢ <;>
      linear_combination row

/-- Probe with all letters Z except for the left endpoint. -/
theorem last_endpoint_row {N n} (hN : 2 * (n + 3) ≤ N) (p : Parameters) (B : Block)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic p N) Q)
    (s : Fin N) (shape : TopShapeAt Q n s) :
    (B * epsilon) * rightStub Q n (offset s 1) = (p.b 0 : ℂ) • (topBlock Q n s * selectY) := by
  have probe (a : Fin 2) := canonical_marked_row hN p B ex hy hQ s shape (plane a) .Z .Z .Z .Z
    (zRun n) (zRun n) (plane a :: zRun (n + 1)) [] (zRun_length _) (zRun_length _)
    (congrArg (List.cons (plane a)) (run_rotate n .Z))
    (by simp [zRun_cons])
    (by
      intro c hc
      have ha := plane_ne_I a
      simp [zRun] at hc
      aesop)
    (by simp [Allowed, Nat.add_assoc])
  ext a b
  have row := probe a
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left i_factor
  fin_cases a <;> fin_cases b <;>
    simp [-mul_eq_zero, Fin.sum_univ_two, plane, Pauli.phase, Pauli.combine, rightStub, epsilon, selectY,
      topBlock, Matrix.mul_apply, zRun_snoc] at row ⊢ <;>
      linear_combination -row

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
