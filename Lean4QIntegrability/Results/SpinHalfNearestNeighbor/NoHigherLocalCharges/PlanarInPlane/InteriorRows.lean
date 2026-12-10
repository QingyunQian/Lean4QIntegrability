module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.CanonicalRows

/-! Move the marked Y across a full probe. The formulas include the two
adjacent-end cases, which coincide for physical range three. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Chain (offset)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters hamiltonian)

private def neighbor (i : ℕ) : Pauli := if i = 0 then .Y else .Z

private def remainingLeft (i j : ℕ) : List Pauli :=
  match i with
  | 0 => zRun j
  | t + 1 => zRun t ++ .Y :: zRun j

private def remainingRight (i j : ℕ) : List Pauli :=
  match j with
  | 0 => zRun i
  | t + 1 => zRun i ++ .Y :: zRun t

private theorem left_split (i j : ℕ) :
    neighbor i :: remainingLeft i j = zRun i ++ .Y :: zRun j := by
  cases i <;> rfl

private theorem right_split (i j : ℕ) :
    remainingRight i j ++ [neighbor j] = zRun i ++ .Y :: zRun j := by
  cases j with
  | zero => rfl
  | succ j => simp [remainingRight, neighbor, zRun_snoc j, List.append_assoc]

noncomputable def leftSource {N} (Q : Op (Fin 2) (Fin N)) (i j : ℕ) (s : Fin N) : Block :=
  match i with
  | 0 => leftStub Q j s
  | t + 1 => midBlock Q t j s

noncomputable def rightSource {N} (Q : Op (Fin 2) (Fin N)) (i j : ℕ) (s : Fin N) : Block :=
  match j with
  | 0 => rightStub Q i s
  | t + 1 => midBlock Q i t s

private theorem run_slide (n : ℕ) : zRun n ++ [.Z] = .Z :: zRun n :=
  (zRun_snoc n).symm.trans (zRun_cons n)

private theorem field_restores_top {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (a b : Fin 2) (i j : ℕ) :
    listCoeff Q s ((plane a :: zRun i) ++ .Z :: (zRun j ++ [plane b])) =
      topBlock Q (i + j) s a b := by
  have join : zRun (i + j + 1) = zRun i ++ .Z :: zRun j := by
    rw [Nat.add_assoc, zRun, List.replicate_add, List.replicate_succ]
    rfl
  simp [topBlock, join, List.append_assoc]

private theorem axial_field_zero {N i j} {Q : Op (Fin 2) (Fin N)} {s : Fin N}
    (shape : TopShapeAt Q (i + j) s) (a b : Fin 2) :
    listCoeff Q s ((plane a :: zRun i) ++ .X :: (zRun j ++ [plane b])) = 0 := by
  let letters := (plane a :: zRun i) ++ Pauli.X :: (zRun j ++ [plane b])
  have len : letters.length = i + j + 3 := by simp [letters]; omega
  let w := readList letters len
  change (placedList s letters).coeff Q = 0
  rw [← placed_readList s letters len]
  refine shape w ?_ ?_ ⟨i + 1, by omega⟩ ?_
  · exact plane_ne_I a
  · have e : w (Fin.last (i + j + 2)) = plane b := by
      simp [w, readList, letters, List.getElem_append_right, show i ≤ i + j + 1 by omega,
        show i + j + 1 - i = j + 1 by omega]
    rw [e]; exact plane_ne_I b
  · have e : w ⟨i + 1, by omega⟩ = .X := by simp [w, readList, letters]
    simp [e, Allowed]; omega

/-- At the marked interior letter only the X field can produce a surviving
top source. The directed bonds shorten the probe to the two neighboring
blocks. The two numbers count Z letters on each side of the mark. -/
theorem marked_interior_row {N i j} (hN : 2 * (i + j + 3) ≤ N) (p : Parameters) (B : Block)
    (ex : p.J.map Complex.ofReal = padPlane B) (hy : p.b 1 = 0)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (i + j + 3) (hamiltonian .periodic p N) Q)
    (s : Fin N) (shape : TopShapeAt Q (i + j) s) :
    (B * epsilon) * leftSource Q i j (offset s 1) - rightSource Q i j s * (epsilon * B) =
      (p.b 0 : ℂ) • topBlock Q (i + j) s := by
  have fullWord (a b : Fin 2) :
      plane a :: neighbor i :: (remainingLeft i j ++ [plane b]) =
        (plane a :: zRun i) ++ .Y :: (zRun j ++ [plane b]) := by
    simpa [List.append_assoc] using congrArg (fun m => plane a :: (m ++ [plane b])) (left_split i j)
  have both (a b : Fin 2) :
      plane a :: neighbor i :: (remainingLeft i j ++ [plane b]) =
        (plane a :: remainingRight i j) ++ [neighbor j, plane b] := by
    simpa [List.append_assoc] using congrArg (fun m => plane a :: (m ++ [plane b]))
      ((left_split i j).trans (right_split i j).symm)
  have llen : (remainingLeft i j).length = i + j := by cases i <;> simp [remainingLeft]; omega
  have rlen : (remainingRight i j).length = i + j := by cases j <;> simp [remainingRight]
  have probe (a b : Fin 2) := canonical_marked_row hN p B ex hy hQ s shape
    (plane a) (neighbor i) (neighbor j) (plane b) .Y (remainingLeft i j) (remainingRight i j)
    (plane a :: zRun i) (zRun j ++ [plane b]) llen rlen (both a b) (fullWord a b)
    (by
      intro c hc
      rw [fullWord] at hc
      have ha := plane_ne_I a
      have hb := plane_ne_I b
      simp [zRun] at hc
      aesop)
    (by simp [Allowed]; omega)
  ext a b
  have row := probe a b
  dsimp only at row
  simp only [Pauli.phase, Pauli.combine, field_restores_top, axial_field_zero shape,
    mul_zero, add_zero] at row
  apply sub_eq_zero.mp
  apply (mul_eq_zero.mp ?_).resolve_left (mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0) Complex.I_ne_zero)
  cases i <;> cases j <;> fin_cases a <;> fin_cases b <;>
    simp [-mul_eq_zero, neighbor, remainingLeft, remainingRight, leftSource, rightSource,
      leftStub, rightStub, midBlock, Fin.sum_univ_two, plane,
      Matrix.mul_apply, Matrix.vecMul, dotProduct, epsilon, zRun_cons,
      show zRun 0 = [] from rfl, run_slide, List.append_assoc] at row ⊢ <;>
      linear_combination row

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
