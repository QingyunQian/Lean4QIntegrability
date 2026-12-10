module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.OpenEquation
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.EndpointResponse

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Chain (offset)
open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed (termResponse termResponse_placed)

private theorem full_place {n} (w : PauliWord (n + 1)) : placed 0 w = w := by
  funext i
  have eq := placed_at (0 : Fin (n + 1)) w (le_refl _) i
  have atI : offset (0 : Fin (n + 1)) i.val = i := Fin.ext (by
    change (0+i.val)%(n + 1) = i.val; rw [Nat.zero_add, Nat.mod_eq_of_lt i.isLt])
  rwa [atI] at eq

private theorem padded_frame {n} (w : PauliWord (n + 1)) :
    frame .I w .I = placed (⟨1,by omega⟩ : Fin (n + 3)) w := by
  let l : Fin (n + 3) := ⟨1,by omega⟩
  have e := placed_cons_I (0 : Fin (n + 3)) (Fin.snoc w .I : PauliWord (n + 2)) (by omega) (by omega)
  rw [full_place, placed_snoc_I _ _ (by omega)] at e
  have eq : offset (0 : Fin (n + 3)) 1 = l := Fin.ext (show 1%(n + 3) = 1 from Nat.mod_eq_of_lt (by omega))
  rw [eq] at e
  exact e

private theorem phase_I_r (a : Pauli) : a.phase .I = 1 := by cases a <;> rfl
private theorem phase_I_l (a : Pauli) : Pauli.I.phase a = 1 := by cases a <;> rfl
private theorem combine_I_r (a : Pauli) : a.combine .I = a := by cases a <;> rfl

theorem response_frame {n} (c : PauliWord (n + 2) → ℂ) (x y : Pauli) (w v : PauliWord n) :
    termResponse c (frame x w y) (frame .I v .I) = termResponse (fun u => c (frame x u y)) w v := by
  have comb : PauliWord.combine (frame x w y) (frame .I v .I) = frame x (w.combine v) y := by
    funext i
    refine Fin.cases ?_ (fun j => Fin.lastCases ?_ (fun t => ?_) j) i <;>
      simp [frame, PauliWord.combine, combine_I_r]
  have phase (x y a b : Pauli) (u v : PauliWord n) :
      PauliWord.phase (frame x u y) (frame a v b) = x.phase a * (u.phase v * y.phase b) := by
    unfold PauliWord.phase frame
    rw [Fin.prod_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last]
  simp only [termResponse, comb, phase, phase_I_l, phase_I_r, one_mul, mul_one]

/-- For a bond or field wholly inside the two endpoint letters, the response
commutes with restriction to the specified endpoints. -/
theorem inside_response {n k} (c : PauliWord (n + 3) → ℂ) (x y : Pauli) (w : PauliWord (n + 1))
    (d : Fin (n + 1)) (v : PauliWord k) (fits : d.val + k ≤ n + 1) :
    termResponse c (frame x w y) (placed d.castSucc.succ v) =
    termResponse (fun u => c (frame x u y)) w (placed d v) := by
  let l : Fin (n + 3) := ⟨1,by omega⟩
  have e : d.castSucc.succ = offset l d.val := Fin.ext (by
    change d.val+1=(1+d.val)%(n + 3)
    rw [Nat.mod_eq_of_lt (by have := d.isLt; omega)]
    omega)
  rw [e, ← placed_nested l d v fits (by omega : n + 1 ≤ n + 3), ← padded_frame, response_frame]

private theorem left_field {n} (a : Pauli) :
    placed (0 : Fin (n + 2)) (![a] : PauliWord 1) = placed 0 (![a,.I] : PauliWord 2) := by
  have eq := placed_snoc_I (0 : Fin (n + 2)) (![a] : PauliWord 1) (by omega)
  have extend : Fin.snoc (![a] : PauliWord 1) .I = (![a,.I] : PauliWord 2) := by
    funext i; fin_cases i <;> rfl
  rw [extend] at eq
  exact eq.symm

private theorem right_field {n} (a : Pauli) :
    placed (Fin.last (n + 1)) (![a] : PauliWord 1) = placed (Fin.last n).castSucc (![.I,a] : PauliWord 2) := by
  have eq := placed_cons_I (Fin.last n).castSucc (![a] : PauliWord 1) (by decide) (by omega)
  have extend : Fin.cons .I (![a] : PauliWord 1) = (![.I,a] : PauliWord 2) := by
    funext i; fin_cases i <;> rfl
  have step : offset (Fin.last n).castSucc 1 = Fin.last (n + 1) :=
    Fin.ext (show (n + 1)%(n + 2) = n + 1 from Nat.mod_eq_of_lt (by omega))
  rw [extend, step] at eq
  exact eq.symm

/-- Open-chain commutator on a nonempty interior expressed in Pauli coefficients. -/
noncomputable def action {n} (p : Parameters) (c : PauliWord (n + 1) → ℂ) (w : PauliWord (n + 1)) : ℂ :=
  (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) * ∑ d : Fin n,
    termResponse c w (placed d.castSucc (![axis a, axis b] : PauliWord 2))) +
  ∑ a : Fin 3, (p.b a : ℂ) * ∑ d : Fin (n + 1), termResponse c w (placed d (![axis a] : PauliWord 1))

/-- Contribution involving the left endpoint together with the first interior site. -/
noncomputable def leftResponse {n} (c : PauliWord (n + 3) → ℂ) (x y : Pauli) (w : PauliWord (n + 1))
    (a b : Pauli) : ℂ :=
  (x.phase a * (w 0).phase b - a.phase x * b.phase (w 0)) *
    c (frame (x.combine a) (Fin.cons ((w 0).combine b) (Fin.tail w)) y)

/-- Contribution involving the right endpoint and the last interior site. -/
noncomputable def rightResponse {n} (c : PauliWord (n + 3) → ℂ) (x y : Pauli) (w : PauliWord (n + 1))
    (a b : Pauli) : ℂ :=
  ((w (Fin.last n)).phase a * y.phase b - a.phase (w (Fin.last n)) * b.phase y) *
    c (frame x (Fin.snoc (Fin.init w) ((w (Fin.last n)).combine a)) (y.combine b))

theorem endpoint_left {n} (c : PauliWord (n + 3) → ℂ) (x y a b : Pauli) (w : PauliWord (n + 1)) :
    termResponse c (frame x w y) (placed 0 (![a,b] : PauliWord 2)) = leftResponse c x y w a b := by
  have form : frame x w y = Fin.cons x (Fin.cons (w 0) (Fin.snoc (Fin.tail w) y)) := by
    unfold frame
    congr 1
    rw [Fin.cons_snoc_eq_snoc_cons (w 0) (Fin.tail w) y, Fin.cons_self_tail]
  rw [form, response_left_raw]
  simp only [leftResponse, frame, Fin.cons_snoc_eq_snoc_cons]

theorem endpoint_right {n} (c : PauliWord (n + 3) → ℂ) (x y a b : Pauli) (w : PauliWord (n + 1)) :
    termResponse c (frame x w y) (placed (Fin.last (n + 1)).castSucc (![a,b] : PauliWord 2)) =
      rightResponse c x y w a b := by
  have form : frame x w y = Fin.snoc (Fin.snoc (Fin.cons x (Fin.init w)) (w (Fin.last n))) y := by
    rw [frame_as_snoc]
    congr 1
    rw [← Fin.cons_snoc_eq_snoc_cons x (Fin.init w) (w (Fin.last n)), Fin.snoc_init_self]
  rw [form, response_right_raw]
  simp only [rightResponse, frame_as_snoc, Fin.cons_snoc_eq_snoc_cons]

/-- Splitting off both strict endpoints leaves the open interior commutator,
the two end bonds, and the fields on the endpoints. -/
theorem action_frame {n} (p : Parameters) (c : PauliWord (n + 3) → ℂ) (x y : Pauli) (w : PauliWord (n + 1)) :
    action p c (frame x w y) =
      action p (fun u => c (frame x u y)) w +
      (∑ a : Fin 3, ∑ b : Fin 3, (p.J a b : ℂ) *
        (leftResponse c x y w (axis a) (axis b) + rightResponse c x y w (axis a) (axis b))) +
      ∑ a : Fin 3, (p.b a : ℂ) *
        ((x.phase (axis a) - (axis a).phase x) * c (frame (x.combine (axis a)) w y) +
         (y.phase (axis a) - (axis a).phase y) * c (frame x w (y.combine (axis a)))) := by
  let C := fun u => c (frame x u y)
  have f (a : Pauli) :
      (∑ i : Fin (n + 3), termResponse c (frame x w y) (placed i (![a] : PauliWord 1))) =
      (∑ i : Fin (n + 1), termResponse C w (placed i (![a] : PauliWord 1))) +
      ((x.phase a-a.phase x)*c (frame (x.combine a) w y) + (y.phase a-a.phase y)*c (frame x w (y.combine a))) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    rw [show (Fin.last (n + 1)).succ = Fin.last (n + 2) by rfl]
    have inn (d : Fin (n + 1)) := inside_response c x y w d (![a] : PauliWord 1) (by have := d.isLt; omega)
    simp only [inn, left_field, right_field, endpoint_left, endpoint_right, leftResponse, rightResponse,
      phase_I_r, phase_I_l, combine_I_r, Fin.cons_self_tail, Fin.snoc_init_self, one_mul, mul_one, C]
    abel
  have b (a b : Pauli) :
      (∑ i : Fin (n + 2), termResponse c (frame x w y) (placed i.castSucc (![a,b] : PauliWord 2))) =
      (∑ i : Fin n, termResponse C w (placed i.castSucc (![a,b] : PauliWord 2))) +
      (leftResponse c x y w a b + rightResponse c x y w a b) := by
    rw [Fin.sum_univ_succ, Fin.sum_univ_castSucc]
    have inn (d : Fin n) := inside_response c x y w d.castSucc (![a,b] : PauliWord 2)
      (by have := d.isLt; change d.val+2 ≤ n + 1; omega)
    change termResponse c (frame x w y) (placed 0 _) +
      ((∑ i : Fin n, termResponse c (frame x w y) (placed i.castSucc.castSucc.succ (![a,b] : PauliWord 2))) +
       termResponse c (frame x w y) (placed (Fin.last (n + 1)).castSucc _)) = _
    simp only [inn, endpoint_left, endpoint_right, C]
    abel
  unfold action
  simp only [b, f, mul_add, Finset.sum_add_distrib, C]
  abel

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
