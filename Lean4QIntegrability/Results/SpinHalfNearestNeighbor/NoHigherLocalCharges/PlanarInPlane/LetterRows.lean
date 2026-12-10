module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane.WindowRows
public import Lean4QIntegrability.Knowledge.Pauli.FramedWord
public import Mathlib.Data.List.OfFn

/-! Local bond and field responses in lists of Pauli letters. A zero leftmost
letter moves the surviving source word by one physical site. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

open Chain (offset)

/-- A finite word on the ring, padded with the identity outside its listed sites. -/
def placedList {N} (s : Fin N) (xs : List Pauli) : PauliWord N := fun i =>
  xs[(i - s).val]?.getD .I

theorem placedList_eq {N} (s : Fin N) (xs : List Pauli) : placedList s xs = placed s xs.get := by
  funext i
  simp only [placedList, placed, List.get_eq_getElem]
  split <;> rename_i h
  · rw [List.getElem?_eq_getElem h]; rfl
  · rw [List.getElem?_eq_none (by omega)]; rfl

theorem placedList_at {N} (s : Fin N) (xs : List Pauli) {d : ℕ} (hd : d < N) :
    placedList s xs (offset s d) = xs[d]?.getD .I := by
  simp [placedList, relative_offset, Nat.mod_eq_of_lt hd]

theorem placedList_snoc_I {N} (s : Fin N) (xs : List Pauli) :
    placedList s (xs ++ [.I]) = placedList s xs := by
  funext i
  let d := (i - s).val
  change (xs ++ [.I])[d]?.getD .I = xs[d]?.getD .I
  by_cases h : d < xs.length
  · rw [List.getElem?_append_left h]
  · rw [List.getElem?_append_right (by omega), List.getElem?_eq_none (by omega : xs.length ≤ d)]
    cases d - xs.length <;> rfl

theorem placedList_cons_I {N} (s : Fin N) (xs : List Pauli) (fits : xs.length + 1 ≤ N) :
    placedList s (.I :: xs) = placedList (offset s 1) xs := by
  cases xs with
  | nil => funext i; simp [placedList, List.getElem?_singleton]; split <;> rfl
  | cons a xs =>
    rw [placedList_eq, placedList_eq]
    have e : (Pauli.I :: a :: xs).get = Fin.cons .I (a :: xs).get := by
      funext i; refine Fin.cases ?_ (fun d => ?_) i
      · rfl
      · simp
    rw [e]; exact placed_cons_I s (a :: xs).get (by simp) fits

private theorem combine_I (a : Pauli) : a.combine .I = a := by cases a <;> rfl

theorem left_bond_input {N : ℕ} (hN : 2 ≤ N) (s : Fin N) (x y a b : Pauli) (xs : List Pauli) :
    (placedList s (x :: y :: xs)).combine (placed s ![a,b]) =
    placedList s (x.combine a :: y.combine b :: xs) := by
  funext i
  let d := (i - s).val
  have hd : d < N := (i - s).isLt
  have pos := offset_relative s i
  change offset s d = i at pos
  rw [← pos]
  simp only [PauliWord.combine, placedList_at s _ hd, bond_letters hN]
  have zero : offset s d = s ↔ d = 0 := by simpa using offset_injective s hd (by omega : 0 < N)
  have one := offset_injective s hd (by omega : 1 < N)
  simp only [zero, one]
  cases d with
  | zero => rfl
  | succ d =>
    cases d with
    | zero => rfl
    | succ d => simp [combine_I]

theorem right_bond_input {N : ℕ} (s : Fin N) (x y a b : Pauli) (xs : List Pauli)
    (fits : xs.length + 2 ≤ N) :
    (placedList s (xs ++ [x,y])).combine (placed (offset s xs.length) ![a,b]) =
    placedList s (xs ++ [x.combine a, y.combine b]) := by
  funext i
  let d := (i - s).val
  have hd : d < N := (i - s).isLt
  have pos : offset s d = i := offset_relative s i
  rw [← pos]
  simp only [PauliWord.combine, placedList_at s _ hd, bond_letters (by omega : 2 ≤ N), offset_add]
  simp only [offset_injective s hd (by omega : xs.length < N),
    offset_injective s hd (by omega : xs.length + 1 < N)]
  by_cases h : d < xs.length
  · simp [List.getElem?_append_left h, show d ≠ xs.length by omega,
      show d ≠ xs.length + 1 by omega, combine_I]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
  by_cases z : d = xs.length
  · simp [z]
  by_cases o : d = xs.length + 1
  · simp [o]
  have big : 2 ≤ d - xs.length := by omega
  simp [z, o, List.getElem?_eq_none (by simpa using big : [x,y].length ≤ d - xs.length),
    List.getElem?_eq_none (by simpa using big : [x.combine a,y.combine b].length ≤ d - xs.length), combine_I]

/-- Pull a field back through the test word at its marked site. -/
theorem field_input {N : ℕ} (s : Fin N) (x a : Pauli) (pre post : List Pauli) (fits : pre.length < N) :
    (placedList s (pre ++ x :: post)).combine (placed (offset s pre.length) ![a]) =
    placedList s (pre ++ x.combine a :: post) := by
  funext i
  let d := (i - s).val
  have hd : d < N := (i - s).isLt
  have pos : offset s d = i := offset_relative s i
  rw [← pos]
  simp only [PauliWord.combine, placedList_at s _ hd, one_site_letters, offset_injective s hd fits]
  by_cases h : d < pre.length
  · simp [List.getElem?_append_left h, show d ≠ pre.length by omega, combine_I]
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
  by_cases z : d = pre.length
  · simp [z]
  · obtain ⟨l, hl⟩ : ∃ l, d - pre.length = l + 1 := ⟨d - pre.length - 1, by omega⟩
    simp [z, hl, combine_I]

/-- The actual Pauli coefficient on the ring, parametrized by a finite list
and its physical start. -/
noncomputable def listCoeff {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (xs : List Pauli) : ℂ :=
  (placedList s xs).coeff Q

@[simp] theorem listCoeff_snoc_I {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (xs : List Pauli) :
    listCoeff Q s (xs ++ [.I]) = listCoeff Q s xs := by simp [listCoeff, placedList_snoc_I]

theorem listCoeff_cons_I {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (xs : List Pauli)
    (fits : xs.length + 1 ≤ N) : listCoeff Q s (.I :: xs) = listCoeff Q (offset s 1) xs := by
  simp [listCoeff, placedList_cons_I s xs fits]

theorem left_list_response {N} (hN : 2 ≤ N) (Q : Op (Fin 2) (Fin N)) (s : Fin N)
    (x y a b : Pauli) (xs : List Pauli) :
    (placedList s (x :: y :: xs)).response (placed s ![a,b]) Q =
      bondFactor x y a b * listCoeff Q s (x.combine a :: y.combine b :: xs) := by
  rw [bond_response hN, left_bond_input hN]
  have zero : placedList s (x :: y :: xs) s = x := by
    simpa using placedList_at s (x :: y :: xs) (by omega : 0 < N)
  simp [zero, placedList_at s _ (by omega : 1 < N), listCoeff]

theorem right_list_response {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N)
    (x y a b : Pauli) (xs : List Pauli) (fits : xs.length + 2 ≤ N) :
    (placedList s (xs ++ [x,y])).response (placed (offset s xs.length) ![a,b]) Q =
      bondFactor x y a b * listCoeff Q s (xs ++ [x.combine a,y.combine b]) := by
  rw [bond_response (by omega), right_bond_input s x y a b xs fits]
  simp [offset_add, placedList_at s _ (by omega : xs.length < N),
    placedList_at s _ (by omega : xs.length + 1 < N), listCoeff]

theorem field_list_response {N} (Q : Op (Fin 2) (Fin N)) (s : Fin N) (x a : Pauli)
    (pre post : List Pauli) (fits : pre.length < N) :
    (placedList s (pre ++ x :: post)).response (placed (offset s pre.length) ![a]) Q =
      (x.phase a - a.phase x) * listCoeff Q s (pre ++ x.combine a :: post) := by
  rw [field_response, field_input s x a pre post fits]
  simp [placedList_at s _ fits, listCoeff]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
