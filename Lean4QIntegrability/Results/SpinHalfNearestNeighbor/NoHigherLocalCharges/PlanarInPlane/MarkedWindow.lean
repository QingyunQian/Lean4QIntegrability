module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.DefectRow

/-! The three physical responses of a full test word with one letter excluded
by the highest-range shape. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Chain (offset)
open Lean4QIntegrability.SpinHalfNearestNeighbor (Parameters axis hamiltonian)

/-- Allowed highest-range letters in the plane frame. -/
def Allowed (k i : ℕ) (a : Pauli) : Prop :=
  if i = 0 ∨ i + 1 = k then a = .X ∨ a = .Y else a = .Z

/-- Highest-range vanishing expressed pointwise for a physical charge. -/
def TopShapeAt {N} (Q : Op (Fin 2) (Fin N)) (n : ℕ) (s : Fin N) : Prop :=
  ∀ (u : PauliWord (n + 3)), u 0 ≠ .I → u (Fin.last (n + 2)) ≠ .I →
    ∀ i : Fin (n + 3), ¬ Allowed (n + 3) i.val (u i) → (placed s u).coeff Q = 0

def readList (xs : List Pauli) {k : ℕ} (size : xs.length = k) : PauliWord k :=
  fun i => xs[↑i]'(by rw [size]; exact i.isLt)

theorem placed_readList {N k} (s : Fin N) (xs : List Pauli) (size : xs.length = k) :
    placed s (readList xs size) = placedList s xs := by subst k; rw [placedList_eq]; rfl

theorem TopShapeAt.gap {N n} {Q : Op (Fin 2) (Fin N)} {s : Fin N} (shape : TopShapeAt Q n s)
    (u : PauliWord (n + 3)) (hl : u 0 ≠ .I) (hr : u (Fin.last (n + 2)) ≠ .I)
    (gap : ∃ i, u i = .I) : (placed s u).coeff Q = 0 := by
  obtain ⟨i, hi⟩ := gap
  apply shape u hl hr i
  simp [hi, Allowed]

private theorem left_gap {N n} {Q : Op (Fin 2) (Fin N)} {s : Fin N} (shape : TopShapeAt Q n s)
    (u : Pauli) (hu : u ≠ .I) (xs : List Pauli) (z : Pauli) (hz : z ≠ .I)
    (hxs : xs.length = n) : listCoeff Q s (u :: .I :: (xs ++ [z])) = 0 := by
  let letters := u :: .I :: (xs ++ [z])
  have len : letters.length = n + 3 := by simp [letters, hxs, Nat.add_assoc]
  let w := readList letters len
  change (placedList s letters).coeff Q = 0
  rw [← placed_readList s letters len]
  apply shape.gap w
  · exact hu
  · simpa [w, readList, letters, ← hxs] using hz
  · exact ⟨1, rfl⟩

private theorem right_gap {N n} {Q : Op (Fin 2) (Fin N)} {s : Fin N} (shape : TopShapeAt Q n s)
    (x : Pauli) (hx : x ≠ .I) (xs : List Pauli) (u : Pauli) (hu : u ≠ .I)
    (hxs : xs.length = n) : listCoeff Q s (x :: (xs ++ [.I, u])) = 0 := by
  let letters := x :: (xs ++ [.I, u])
  have len : letters.length = n + 3 := by simp [letters, hxs, Nat.add_assoc]
  let w := readList letters len
  change (placedList s letters).coeff Q = 0
  rw [← placed_readList s letters len]
  apply shape.gap w
  · exact hx
  · simpa [w, readList, letters, ← hxs] using hu
  · refine ⟨⟨n + 1, by omega⟩, ?_⟩
    simp [w, readList, letters, ← hxs]

/-- At fixed physical position the two shortened sources start at different
sites. The remaining source has full range and is obtained by changing the
marked field letter. -/
theorem marked_window_row {N n} (hN : 2 * (n + 3) ≤ N) (p : Parameters)
    {Q : Op (Fin 2) (Fin N)} (hQ : Chain.IsLocalCharge .periodic (n + 3) (hamiltonian .periodic p N) Q)
    (s : Fin N) (shape : TopShapeAt Q n s) (x l r y mark : Pauli) (tail head pre post : List Pauli)
    (ltail : tail.length = n) (lhead : head.length = n)
    (eqright : x :: l :: (tail ++ [y]) = (x :: head) ++ [r, y])
    (eqmark : x :: l :: (tail ++ [y]) = pre ++ mark :: post)
    (full : ∀ a ∈ x :: l :: (tail ++ [y]), a ≠ .I)
    (bad : ¬ Allowed (n + 3) pre.length mark) :
    (∑ a, ∑ b, (p.J a b : ℂ) * (
      (if axis a = x then (l.phase (axis b) - (axis b).phase l) *
        listCoeff Q (offset s 1) (l.combine (axis b) :: (tail ++ [y])) else 0) +
      (if axis b = y then (r.phase (axis a) - (axis a).phase r) *
        listCoeff Q s ((x :: head) ++ [r.combine (axis a)]) else 0))) +
      ∑ a, (p.b a : ℂ) * ((mark.phase (axis a) - (axis a).phase mark) *
        listCoeff Q s (pre ++ mark.combine (axis a) :: post)) = 0 := by
  let letters := x :: l :: (tail ++ [y])
  have len : letters.length = n + 3 := by simp [letters, ltail, Nat.add_assoc]
  let w := readList letters len
  have good (i : Fin (n + 3)) : w i ≠ .I := full _ (List.getElem_mem _)
  have mfit : pre.length < n + 3 := by
    have e : (pre ++ mark :: post).length = n + 3 := eqmark ▸ len
    simp at e; omega
  let d : Fin (n + 3) := ⟨pre.length, mfit⟩
  have value : w d = mark := by simp [w, readList, letters, eqmark, d]
  have wrong (u : PauliWord (n + 3)) (hl : u 0 ≠ .I) (hr : u (Fin.last (n + 2)) ≠ .I)
      (hm : u d = w d) : (placed s u).coeff Q = 0 := by
    apply shape u hl hr d
    rwa [hm, value]
  have row := one_defect_row hN p hQ s w good d shape.gap wrong
  have actual : placed s w = placedList s letters := placed_readList s letters len
  rw [actual] at row
  have hx := full x (by simp)
  have hy := full y (by simp)
  have hl := full l (by simp)
  have hr := full r (by rw [eqright]; simp)
  have left (a b : Fin 3) := trimmed_left_list Q s x l (axis a) (axis b) (tail ++ [y])
    (by simp [ltail]; omega) hx hl (XYZZeroField.axis_ne_I _) (XYZZeroField.axis_ne_I _)
    (fun u hu => left_gap shape u hu tail y hy ltail)
  have right (a b : Fin 3) := trimmed_right_list Q s r y (axis a) (axis b) (x :: head)
    (by simp [lhead]; omega) hr hy (XYZZeroField.axis_ne_I _) (XYZZeroField.axis_ne_I _)
    (fun u hu => right_gap shape x hx head u hu lhead)
  have left' (a b : Fin 3) : (placedList s letters).response (placed s ![axis a, axis b]) Q = _ := left a b
  have right' (a b : Fin 3) : (placedList s letters).response
      (placed (offset s (n + 1)) ![axis a, axis b]) Q =
      (if axis b = y then (r.phase (axis a) - (axis a).phase r) *
        listCoeff Q s ((x :: head) ++ [r.combine (axis a)]) else 0) := by
    have shift : (x :: head).length = n + 1 := by simp [lhead]
    have e := right a b
    rw [shift, ← eqright] at e
    exact e
  have field (a : Fin 3) : (placedList s letters).response (placed (offset s d.val) ![axis a]) Q =
      (mark.phase (axis a) - (axis a).phase mark) * listCoeff Q s (pre ++ mark.combine (axis a) :: post) := by
    have e := field_list_response Q s mark (axis a) pre post (by omega)
    rw [← eqmark] at e
    exact e
  simpa only [left', right', field] using row

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
