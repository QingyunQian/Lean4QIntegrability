module

public import Lean4QIntegrability.Knowledge.Pauli.Window
public import Mathlib.Data.Fin.Tuple.Basic

@[expose] public section

namespace Lean4QIntegrability

open Chain (offset)

/-- A word extended by one Pauli letter at each end. -/
def frame {n} (a : Pauli) (middle : PauliWord n) (b : Pauli) : PauliWord (n+2) :=
  Fin.cons a (Fin.snoc middle b)

theorem frame_as_snoc {n} (a : Pauli) (middle : PauliWord n) (b : Pauli) :
    frame a middle b = Fin.snoc (Fin.cons a middle) b :=
  Fin.cons_snoc_eq_snoc_cons _ _ _

@[simp] theorem frame_first {n} (a : Pauli) (middle : PauliWord n) (b : Pauli) :
    frame a middle b 0 = a := Fin.cons_zero _ _

@[simp] theorem frame_last {n} (a : Pauli) (middle : PauliWord n) (b : Pauli) :
    frame a middle b (Fin.last (n+1)) = b := by rw [frame_as_snoc, Fin.snoc_last]

theorem placed_cons_I {N n} (s : Fin N) (v : PauliWord n) (hn : 0 < n) (fits : n + 1 ≤ N) :
    placed s (Fin.cons .I v) = placed (offset s 1) v := by
  let a : Fin (n+1) := ⟨1,by omega⟩
  have fit : a.val+n ≤ n+1 := by change 1+n ≤ n+1; omega
  have eq : Fin.cons .I v = placed a v := by
    funext i
    refine Fin.cases ?_ (fun d => ?_) i
    · simp [placed_on_interval a v fit,a]
    · have e : d.succ = offset a d.val := by
        apply Fin.ext
        change d.val+1=(1+d.val)%(n+1)
        rw [Nat.mod_eq_of_lt (by have := d.isLt; omega)]
        omega
      rw [Fin.cons_succ, e, placed_at a v (by omega)]
  rw [eq, placed_nested s a v fit fits]

theorem placed_snoc_I {N n} (s : Fin N) (v : PauliWord n) (fits : n + 1 ≤ N) :
    placed s (Fin.snoc v .I) = placed s v := by
  let a : Fin (n+1) := 0
  have fit : a.val+n ≤ n+1 := by simp [a]
  have eq : Fin.snoc v .I = placed a v := by
    funext i
    refine Fin.lastCases ?_ (fun d => ?_) i
    · simp [placed_on_interval a v fit,a]
    · have e : d.castSucc = offset a d.val := by
        apply Fin.ext
        change d.val = (0+d.val)%(n+1)
        simp [Nat.mod_eq_of_lt (Nat.lt_succ_of_lt d.isLt)]
      rw [Fin.snoc_castSucc, e, placed_at a v (by omega)]
  rw [eq, placed_nested s a v fit fits]
  simp [a]

/-- A cyclic transfer and an obstruction at the first interior letter eliminate
every word with a forbidden letter, independent of the site's coefficients. -/
theorem rotation_nonX {N n} (F : Fin N → PauliWord (n + 1) → ℂ)
    (head_zero : ∀ s xs, xs 0 ≠ .X → F s xs = 0)
    (step : ∀ s (xs : PauliWord n), F s (Fin.cons .X xs) = F (offset s 1) (Fin.snoc xs .X))
    (s : Fin N) (middle : PauliWord (n + 1)) (i : Fin (n + 1)) (diff : middle i ≠ .X) : F s middle = 0 := by
  have descend (d : ℕ) (hd : d<n+1) (j : Fin N) (xs : PauliWord (n+1)) (h : xs ⟨d,hd⟩ ≠ .X) :
      F j xs = 0 := by
    induction d generalizing j xs with
    | zero => exact head_zero j xs h
    | succ d ih =>
      by_cases hx : xs 0 = .X
      · have shape : xs = Fin.cons .X (Fin.tail xs) := by simpa [hx] using (Fin.cons_self_tail xs).symm
        have move := step j (Fin.tail xs)
        rw [← shape] at move
        refine move.trans (ih (by omega) (offset j 1) (Fin.snoc (Fin.tail xs) .X) ?_)
        have hit : d<n := by omega
        change (Fin.snoc (Fin.tail xs) Pauli.X : PauliWord (n+1)) (⟨d,hit⟩ : Fin n).castSucc ≠ Pauli.X
        rw [Fin.snoc_castSucc]
        exact h
      · exact head_zero j xs hx
  exact descend i.val i.isLt s middle diff

theorem rotation_constant {N n} (F : Fin N → PauliWord (n + 1) → ℂ)
    (step : ∀ s (xs : PauliWord n), F s (Fin.cons .X xs) = F (offset s 1) (Fin.snoc xs .X))
    (s t : Fin N) : F s (fun _ => .X) = F t (fun _ => .X) := by
  let xs : PauliWord n := fun _ => .X
  have left : Fin.cons .X xs = fun _ : Fin (n+1) => Pauli.X := by
    funext d; refine Fin.cases ?_ (fun _ => ?_) d <;> simp [xs]
  have right : Fin.snoc xs .X = fun _ : Fin (n+1) => Pauli.X := by
    funext d; refine Fin.lastCases ?_ (fun _ => ?_) d <;> simp [xs]
  have move (j : Fin N) : F j (fun _ => .X) = F (offset j 1) (fun _ => .X) := by
    simpa only [left,right] using step j xs
  have all_offsets (d : ℕ) : F s (fun _ => .X) = F (offset s d) (fun _ => .X) := by
    induction d with
    | zero => simp
    | succ d ih => exact ih.trans (by simpa [offset_add] using move (offset s d))
  simpa only [offset_relative] using all_offsets (t-s).val

theorem split_frame {n} (v : PauliWord (n + 2)) :
    frame (v 0) (Fin.init (Fin.tail v)) (v (Fin.last (n+1))) = v := by
  have he : v (Fin.last (n+1)) = Fin.tail v (Fin.last n) := rfl
  rw [frame,he,Fin.snoc_init_self,Fin.cons_self_tail]

end Lean4QIntegrability
