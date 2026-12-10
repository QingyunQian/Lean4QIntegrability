module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.EndpointEquation

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed (termResponse)

private theorem phase_I_r (a : Pauli) : a.phase .I = 1 := by cases a <;> rfl
private theorem phase_I_l (a : Pauli) : Pauli.I.phase a = 1 := by cases a <;> rfl
private theorem combine_I_r (a : Pauli) : a.combine .I = a := by cases a <;> rfl
private theorem phase_self (a : Pauli) : a.phase a = 1 := by cases a <;> rfl

private theorem bond_left {n} (a b : Pauli) :
    placed (0 : Fin (n + 2)) (![a, b] : PauliWord 2) =
      Fin.cons a (Fin.cons b (fun _ : Fin n => .I)) := by
  funext i
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun t => ?_) j) i
  · have eq := placed_at (0 : Fin (n + 2)) (![a, b] : PauliWord 2) (by omega) 0
    simpa using eq
  · have eq := placed_at (0 : Fin (n + 2)) (![a, b] : PauliWord 2) (by omega) 1
    have one : offset (0 : Fin (n + 2)) 1 = (0 : Fin (n + 1)).succ := Fin.ext (by
      change 1 % (n + 2) = 1; exact Nat.mod_eq_of_lt (by omega))
    simpa [one] using eq
  · simp only [Fin.cons_succ]
    rw [placed_on_interval _ _ (by simp)]
    simp [show ¬t.val + 1 + 1 < 2 by omega]

private theorem bond_right {n} (a b : Pauli) :
    placed (Fin.last n).castSucc (![a, b] : PauliWord 2) =
      Fin.snoc (Fin.snoc (fun _ : Fin n => .I) a) b := by
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) i
  · have eq := placed_at (Fin.last n).castSucc (![a, b] : PauliWord 2) (by omega) 1
    have one : offset (Fin.last n).castSucc 1 = Fin.last (n + 1) := Fin.ext
      (show (n + 1) % (n + 2) = n + 1 from Nat.mod_eq_of_lt (by omega))
    simpa [one] using eq
  · have eq := placed_at (Fin.last n).castSucc (![a, b] : PauliWord 2) (by omega) 0
    simpa using eq
  · simp only [Fin.snoc_castSucc]
    rw [placed_on_interval _ _ (by simp)]
    simp [Nat.not_le.mpr t.isLt]

private theorem response_left_raw {n} (c : PauliWord (n + 2) → ℂ) (a b x y : Pauli) (rest : PauliWord n) :
    termResponse c (Fin.cons x (Fin.cons y rest)) (placed 0 (![a, b] : PauliWord 2)) =
      (x.phase a * y.phase b - a.phase x * b.phase y) *
      c (Fin.cons (x.combine a) (Fin.cons (y.combine b) rest)) := by
  rw [bond_left]
  unfold termResponse
  have comb : PauliWord.combine (Fin.cons x (Fin.cons y rest) : PauliWord (n + 2))
      (Fin.cons a (Fin.cons b fun _ : Fin n => .I)) =
      Fin.cons (x.combine a) (Fin.cons (y.combine b) rest) := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun t => ?_) j) i <;>
      simp [PauliWord.combine, combine_I_r]
  rw [comb]
  simp [PauliWord.phase, Fin.prod_univ_succ, phase_I_r, phase_I_l]

private theorem response_right_raw {n} (c : PauliWord (n + 2) → ℂ) (a b x y : Pauli) (rest : PauliWord n) :
    termResponse c (Fin.snoc (Fin.snoc rest x) y) (placed (Fin.last n).castSucc (![a, b] : PauliWord 2)) =
      (x.phase a * y.phase b - a.phase x * b.phase y) *
      c (Fin.snoc (Fin.snoc rest (x.combine a)) (y.combine b)) := by
  rw [bond_right]
  unfold termResponse
  have comb : PauliWord.combine (Fin.snoc (Fin.snoc rest x) y : PauliWord (n + 2))
      (Fin.snoc (Fin.snoc (fun _ : Fin n => .I) a) b) =
      Fin.snoc (Fin.snoc rest (x.combine a)) (y.combine b) := by
    funext i
    refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) i <;>
      simp [PauliWord.combine, combine_I_r]
  rw [comb]
  simp [PauliWord.phase, Fin.prod_univ_castSucc, phase_I_r, phase_I_l]

/-- A nonzero commutator on the first bond must cancel the first tested
letter. Its remaining response acts on the first letter of the shorter word. -/
theorem response_left {N n} (gap : (n + 3) + (n + 2) ≤ N)
    (Q : Op (Fin 2) (Fin N)) (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2))
    (start : Fin N) (a b x y : Pauli) (rest : PauliWord (n + 1)) (nonempty : rest (Fin.last n) ≠ .I) :
    termResponse (fun u => (placed start u).coeff Q) (Fin.cons x (Fin.cons y rest))
        (placed 0 (![a, b] : PauliWord 2)) =
      if a = x then (y.phase b - b.phase y) *
        (placed (offset start 1) (Fin.cons (y.combine b) rest)).coeff Q else 0 := by
  rw [response_left_raw]
  by_cases same : a = x
  · subst a
    simp [phase_self, (Pauli.combine_eq_I x x).mpr rfl, placed_cons_I start (Fin.cons (y.combine b) rest : PauliWord (n + 2)) (by omega) (by omega)]
  · let w : PauliWord (n + 3) := Fin.cons (x.combine a) (Fin.cons (y.combine b) rest)
    have first : w 0 ≠ .I := by simpa [w] using Ne.symm same
    have last : w (Fin.last (n + 2)) ≠ .I := by
      change w (Fin.last n).succ.succ ≠ .I
      simpa only [w, Fin.cons_succ] using nonempty
    have vanish := coeff_placed_zero hQ start w gap (fun within =>
      (Nat.lt_irrefl (n + 2)) (by simpa using within 0 (Fin.last (n + 2)) first last))
    change _ * (placed start w).coeff Q = _
    simp [same, vanish]

/-- At the final bond a nonzero response cancels the last tested letter. -/
theorem response_right {N n} (gap : (n + 3) + (n + 2) ≤ N)
    (Q : Op (Fin 2) (Fin N)) (hQ : Q ∈ Chain.rangeLE (Fin 2) .periodic N (n + 2))
    (start : Fin N) (a b x y : Pauli) (rest : PauliWord (n + 1)) (nonempty : rest 0 ≠ .I) :
    termResponse (fun u => (placed start u).coeff Q) (Fin.snoc (Fin.snoc rest x) y)
        (placed (Fin.last (n + 1)).castSucc (![a, b] : PauliWord 2)) =
      if b = y then (x.phase a - a.phase x) *
        (placed start (Fin.snoc rest (x.combine a))).coeff Q else 0 := by
  rw [response_right_raw]
  by_cases same : b = y
  · subst b
    simp [phase_self, (Pauli.combine_eq_I y y).mpr rfl, placed_snoc_I start (Fin.snoc rest (x.combine a) : PauliWord (n + 2)) (by omega)]
  · let w : PauliWord (n + 3) := Fin.snoc (Fin.snoc rest (x.combine a)) (y.combine b)
    have first : w 0 ≠ .I := by
      change w (0 : Fin (n + 1)).castSucc.castSucc ≠ .I
      simpa only [w, Fin.snoc_castSucc] using nonempty
    have last : w (Fin.last (n + 2)) ≠ .I := by simpa [w] using Ne.symm same
    have vanish := coeff_placed_zero hQ start w gap (fun within =>
      (Nat.lt_irrefl (n + 2)) (by simpa using within 0 (Fin.last (n + 2)) first last))
    change _ * (placed start w).coeff Q = _
    simp [same, vanish]

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
