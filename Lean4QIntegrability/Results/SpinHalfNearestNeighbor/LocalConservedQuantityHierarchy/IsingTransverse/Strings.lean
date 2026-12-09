module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Majorana

/-! Pauli strings on the ring as products of two Majorana operators.

`loc N w s` is the string `w` placed at site `s` of the ring. A translation moves it to another
site (`translate_loc`). While the string does not cross the cut, it is a product of two
Majorana operators: `ends d L R`, the string with `L` and `R` at its two ends and `X` on the
`d - 1` sites between them, is the product of the Majorana operators at its end sites, and a
single `X` is the product of the two Majorana operators of its site. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse

open Chain (offset shift)
open Finset

/-- An embedded Pauli string is the string placed at the start of the block. -/
theorem embed_shift_matrix {m N : ℕ} (j : Fin N) (h : m ≤ N) (w : PauliWord m) :
    Op.embed (shift j h) w.matrix = (placed j w).matrix :=
  PauliWord.embed_matrix _ _ _ (fun a => placed_at j w h a)
    (fun i hi => placed_miss j w i fun d e => hi ⟨d, e.symm⟩)

variable {N : ℕ} [NeZero N]

/-- The Pauli string `w` placed at site `s`, counted around the ring. -/
def loc (N : ℕ) [NeZero N] {m : ℕ} (w : PauliWord m) (s : ℕ) : Op (Fin 2) (Fin N) :=
  (placed (Fin.ofNat N s) w).matrix

theorem loc_val {m : ℕ} (w : PauliWord m) (j : Fin N) : loc N w j.val = (placed j w).matrix := by
  have e : Fin.ofNat N j.val = j := Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt j.isLt])
  rw [loc, e]

theorem translate_loc {m : ℕ} (h : m ≤ N) (w : PauliWord m) (s d : ℕ) :
    translate d (loc N w s) = loc N w (s + d) := by
  have e : offset (Fin.ofNat N s) d = Fin.ofNat N (s + d) := Fin.ext (by simp [offset, Fin.ofNat])
  unfold loc
  rw [← embed_shift_matrix _ h, ← embed_shift_matrix _ h, ← e, ← shift_trans_rot,
    ← Op.embed_embed]
  rfl

/-- A sum over the positions of a ring is the sum of all translates of the term at the
first site. -/
theorem translationSum_matrix {m : ℕ} (h : m ≤ N) (w : PauliWord m) :
    Chain.translationSum .periodic h w.matrix = orbitSum (loc N w 0) := by
  rw [orbitSum_apply]
  simp only [translate_loc h, zero_add]
  rw [← Fin.sum_univ_eq_sum_range (fun d => loc N w d) N]
  simp only [Chain.translationSum, Boundary.starts, embed_shift_matrix, loc_val]

/-- While the string does not cross the cut, its letters sit at the sites `s, …, s + m - 1`. -/
theorem placed_ofNat {m : ℕ} (w : PauliWord m) {s : ℕ} (hs : s < N) (h : s + m ≤ N)
    (i : Fin N) :
    placed (Fin.ofNat N s) w i =
      if h' : s ≤ i.val ∧ i.val < s + m then w ⟨i.val - s, by omega⟩ else .I := by
  have e : Fin.ofNat N s = ⟨s, hs⟩ := Fin.ext (by simp [Fin.ofNat, Nat.mod_eq_of_lt hs])
  rw [e]
  exact placed_on_interval ⟨s, hs⟩ w h i

/-- The string of `d + 1` sites with `L` at its first site, `R` at its last and `X` between. -/
def ends (d : ℕ) (L R : Pauli) : PauliWord (d + 1) :=
  fun i => if i.val = 0 then L else if i.val = d then R else .X

/-- Two tails that end `d ≥ 1` sites apart multiply to a string on the sites between their
ends. -/
theorem tail_mul {s d : ℕ} (hd : 1 ≤ d) (h : s + d < N) (p q : Pauli) :
    (tail N s p).matrix * (tail N (s + d) q).matrix =
      p.phase .X • loc N (ends d (p.combine .X) q) s := by
  rw [PauliWord.matrix_mul, (tail_phase_lt (by omega) (by omega) p q).1, loc]
  congr 2
  funext i
  rw [placed_ofNat _ (by omega) (by omega)]
  by_cases hin : s ≤ i.val ∧ i.val < s + (d + 1)
  · rw [dite_eq_left hin]
    simp only [PauliWord.combine, tail, ends]
    by_cases h₂ : i.val = s
    · simp [h₂, show s < s + d by omega]
    · by_cases h₃ : i.val = s + d
      · simp [h₃, show d ≠ 0 by omega, Pauli.combine]
      · have h₁ : ¬ i.val < s := by omega
        have h₄ : i.val < s + d := by omega
        have h₅ : i.val - s ≠ 0 := by omega
        have h₆ : i.val - s ≠ d := by omega
        simp [h₁, h₂, h₄, h₅, h₆, Pauli.combine]
  · rw [dite_eq_right hin]
    simp only [PauliWord.combine, tail]
    by_cases h₁ : i.val < s
    · simp [h₁, show i.val < s + d by omega]
    · have h₂ : i.val ≠ s := by omega
      have h₃ : ¬ i.val < s + d := by omega
      have h₄ : i.val ≠ s + d := by omega
      simp [h₁, h₂, h₃, h₄, Pauli.combine]

/-- Two tails that end at the same site multiply to one letter at that site. -/
theorem tail_mul_same {s : ℕ} (h : s < N) (p q : Pauli) :
    (tail N s p).matrix * (tail N s q).matrix =
      p.phase q • loc N (fun _ : Fin 1 => p.combine q) s := by
  rw [PauliWord.matrix_mul, tail_phase_same h, loc]
  congr 2
  funext i
  rw [placed_ofNat _ h (by omega)]
  by_cases hin : s ≤ i.val ∧ i.val < s + 1
  · rw [dite_eq_left hin]
    have h₂ : i.val = s := by omega
    simp [PauliWord.combine, tail, h₂]
  · rw [dite_eq_right hin]
    simp only [PauliWord.combine, tail]
    by_cases h₁ : i.val < s
    · simp [h₁]
    · have h₂ : i.val ≠ s := by omega
      simp [h₁, h₂, Pauli.combine]

/-! ### The strings behind the products of two Majorana operators -/

theorem bil_even_even {s d : ℕ} (hd : 1 ≤ d) (h : s + d < N) :
    bil N (2 * s) (2 * s + 2 * d) = Complex.I • loc N (ends d .Y .Z) s := by
  rw [bil, ← Nat.mul_add, maj_two_mul, maj_two_mul, tail_mul hd h]
  rfl

theorem bil_odd_odd {s d : ℕ} (hd : 1 ≤ d) (h : s + d < N) :
    bil N (2 * s + 1) (2 * s + 1 + 2 * d) = (-Complex.I) • loc N (ends d .Z .Y) s := by
  rw [bil, show 2 * s + 1 + 2 * d = 2 * (s + d) + 1 by omega, maj_two_mul_add_one,
    maj_two_mul_add_one, tail_mul hd h]
  rfl

theorem bil_odd_even {s : ℕ} (h : s + 1 < N) :
    bil N (2 * s + 1) (2 * s + 1 + 1) = (-Complex.I) • loc N (ends 1 .Z .Z) s := by
  rw [bil, show 2 * s + 1 + 1 = 2 * (s + 1) by omega, maj_two_mul_add_one, maj_two_mul,
    tail_mul le_rfl h]
  rfl

theorem bil_site {s : ℕ} (h : s < N) :
    bil N (2 * s) (2 * s + 1) = (-Complex.I) • loc N (fun _ : Fin 1 => Pauli.X) s := by
  rw [bil, maj_two_mul, maj_two_mul_add_one, tail_mul_same h]
  rfl

/-- A product of two Majorana operators at different sites moves with the ring as long as it
stays clear of the cut. -/
theorem translate_bil {a b : ℕ} (d : ℕ) (hab : a / 2 < b / 2) (h : b / 2 + d < N) :
    translate d (bil N a b) = bil N (a + 2 * d) (b + 2 * d) := by
  obtain ⟨e, he, hbe⟩ : ∃ e, 1 ≤ e ∧ b / 2 = a / 2 + e := ⟨b / 2 - a / 2, by omega, by omega⟩
  have ha : (a + 2 * d) / 2 = a / 2 + d := by omega
  have hb : (b + 2 * d) / 2 = a / 2 + d + e := by omega
  have la : letter (a + 2 * d) = letter a := by
    simp [letter]
  have lb : letter (b + 2 * d) = letter b := by
    simp [letter]
  rw [bil, bil, maj, maj, maj, maj, ha, hb, la, lb, hbe, tail_mul he (by omega),
    tail_mul he (by omega), map_smul, translate_loc (by omega)]

/-- The sum over all translates identifies products of two Majorana operators that differ by
a translation. -/
theorem orbitSum_bil {a b a' b' : ℕ} (d : ℕ) (ha : a' = a + 2 * d) (hb : b' = b + 2 * d)
    (hab : a / 2 < b / 2) (h : b / 2 + d < N) :
    orbitSum (bil N a' b') = orbitSum (bil N a b) := by
  rw [ha, hb, ← translate_bil d hab h, orbitSum_translate]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse
