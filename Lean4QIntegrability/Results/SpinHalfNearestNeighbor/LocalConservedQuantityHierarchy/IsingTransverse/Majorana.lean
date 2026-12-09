module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse.Rotation
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.IsingMixed.Commutator
import Mathlib.Tactic.NoncommRing

/-! Majorana operators of the chain cut between its last and its first site.

`maj N (2 s)` is `X_0 ⋯ X_{s-1} Z_s` and `maj N (2 s + 1)` is `X_0 ⋯ X_{s-1} Y_s`. For indices
below `2 N` they square to one and anticommute pairwise. The commutator of two products of
two of them is again a combination of such products (`bracket_bil`), and the commutator with a
sum of products at a fixed index distance is evaluated in closed form (`bracket_bil_sum`). -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse

open Finset

variable {N : ℕ}

/-- The string with `X` before site `s`, the letter `p` at `s` and the identity after it. -/
def tail (N s : ℕ) (p : Pauli) : PauliWord N :=
  fun i => if i.val < s then .X else if i.val = s then p else .I

theorem phase_I_left (q : Pauli) : Pauli.phase .I q = 1 := by cases q <;> rfl

theorem phase_I_right (q : Pauli) : Pauli.phase q .I = 1 := by cases q <;> rfl

theorem phase_self (p : Pauli) : p.phase p = 1 := by cases p <;> rfl

/-- Two tails that end at different sites meet in one site with a nontrivial phase, the end
of the shorter one. -/
theorem tail_phase_lt {s t : ℕ} (hst : s < t) (hs : s < N) (p q : Pauli) :
    (tail N s p).phase (tail N t q) = p.phase .X ∧
      (tail N t q).phase (tail N s p) = Pauli.phase .X p := by
  constructor
  · unfold PauliWord.phase
    rw [prod_eq_single (⟨s, hs⟩ : Fin N)]
    · simp [tail, hst]
    · intro i _ hi
      have ne : i.val ≠ s := fun e => hi (Fin.ext e)
      by_cases h : i.val < s
      · have h' : i.val < t := by omega
        simp [tail, h, h', phase_self]
      · simp [tail, h, ne, phase_I_left]
    · intro h
      exact absurd (mem_univ _) h
  · unfold PauliWord.phase
    rw [prod_eq_single (⟨s, hs⟩ : Fin N)]
    · simp [tail, hst]
    · intro i _ hi
      have ne : i.val ≠ s := fun e => hi (Fin.ext e)
      by_cases h : i.val < s
      · have h' : i.val < t := by omega
        simp [tail, h, h', phase_self]
      · simp [tail, h, ne, phase_I_right]
    · intro h
      exact absurd (mem_univ _) h

theorem tail_phase_same {s : ℕ} (hs : s < N) (p q : Pauli) :
    (tail N s p).phase (tail N s q) = p.phase q := by
  unfold PauliWord.phase
  rw [prod_eq_single (⟨s, hs⟩ : Fin N)]
  · simp [tail]
  · intro i _ hi
    have ne : i.val ≠ s := fun e => hi (Fin.ext e)
    by_cases h : i.val < s
    · simp [tail, h, phase_self]
    · simp [tail, h, ne, phase_self]
  · intro h
    exact absurd (mem_univ _) h

/-- The letter of a Majorana operator: Z at even and Y at odd indices. -/
def letter (a : ℕ) : Pauli := if a % 2 = 0 then .Z else .Y

/-- The Majorana operators of the cut chain. -/
def maj (N a : ℕ) : Op (Fin 2) (Fin N) := (tail N (a / 2) (letter a)).matrix

theorem maj_two_mul (s : ℕ) : maj N (2 * s) = (tail N s .Z).matrix := by
  simp [maj, letter]

theorem maj_two_mul_add_one (s : ℕ) : maj N (2 * s + 1) = (tail N s .Y).matrix := by
  have half : (2 * s + 1) / 2 = s := by omega
  simp [maj, letter, half]

theorem maj_mul_self (a : ℕ) : maj N a * maj N a = 1 := by
  have one : (tail N (a / 2) (letter a)).phase (tail N (a / 2) (letter a)) = 1 := by
    simp [PauliWord.phase, phase_self]
  have word : (tail N (a / 2) (letter a)).combine (tail N (a / 2) (letter a)) = fun _ => .I := by
    funext i
    simp [PauliWord.combine]
  rw [maj, PauliWord.matrix_mul, one, word, PauliWord.identity_matrix, one_smul]

private theorem maj_anticomm_lt {a b : ℕ} (hab : a < b) (hb : b < 2 * N) :
    maj N a * maj N b = -(maj N b * maj N a) := by
  rw [maj, maj, PauliWord.matrix_mul, PauliWord.matrix_mul,
    PauliWord.combine_comm (tail N (b / 2) (letter b))]
  by_cases hst : a / 2 < b / 2
  · obtain ⟨h₁, h₂⟩ := tail_phase_lt hst (by omega : a / 2 < N) (letter a) (letter b)
    rw [h₁, h₂, ← neg_smul]
    congr 1
    unfold letter
    split_ifs <;> simp [Pauli.phase]
  · have same : b / 2 = a / 2 := by omega
    have ea : letter a = .Z := by
      have : a % 2 = 0 := by omega
      simp [letter, this]
    have eb : letter b = .Y := by
      have : b % 2 = 1 := by omega
      simp [letter, this]
    rw [same, tail_phase_same (by omega), tail_phase_same (by omega), ea, eb, ← neg_smul]
    congr 1

theorem maj_anticomm {a b : ℕ} (hab : a ≠ b) (ha : a < 2 * N) (hb : b < 2 * N) :
    maj N a * maj N b = -(maj N b * maj N a) := by
  rcases lt_or_gt_of_ne hab with h | h
  · exact maj_anticomm_lt h hb
  · rw [maj_anticomm_lt h ha, neg_neg]

/-- The anticommutation relations of the Majorana operators. -/
theorem maj_anticommutator {a b : ℕ} (ha : a < 2 * N) (hb : b < 2 * N) :
    maj N a * maj N b + maj N b * maj N a = (if a = b then (2 : ℂ) else 0) • 1 := by
  by_cases h : a = b
  · subst h
    rw [maj_mul_self, ite_eq_left rfl, two_smul]
  · rw [ite_eq_right h, zero_smul, maj_anticomm h ha hb, neg_add_cancel]

/-- The commutator of two products of two elements with scalar anticommutators. -/
theorem bracket_mul_mul {R : Type*} [Ring R] [Algebra ℂ R] (x y z w : R) (s₁ s₂ s₃ s₄ : ℂ)
    (h₁ : y * z + z * y = s₁ • 1) (h₂ : x * z + z * x = s₂ • 1)
    (h₃ : y * w + w * y = s₃ • 1) (h₄ : x * w + w * x = s₄ • 1) :
    bracket (x * y) (z * w) = s₁ • (x * w) - s₂ • (y * w) + s₃ • (z * x) - s₄ • (z * y) := by
  have e : x * y * (z * w) - z * w * (x * y) =
      x * (y * z + z * y) * w - (x * z + z * x) * y * w + z * x * (y * w + w * y)
        - z * (x * w + w * x) * y := by noncomm_ring
  rw [bracket, e, h₁, h₂, h₃, h₄]
  simp only [mul_smul_comm, smul_mul_assoc, mul_one, one_mul]

/-- The product of two Majorana operators. -/
def bil (N a b : ℕ) : Op (Fin 2) (Fin N) := maj N a * maj N b

theorem bil_swap {a b : ℕ} (hab : a ≠ b) (ha : a < 2 * N) (hb : b < 2 * N) :
    bil N a b = -bil N b a := maj_anticomm hab ha hb

theorem bracket_bil {a b c d : ℕ} (ha : a < 2 * N) (hb : b < 2 * N) (hc : c < 2 * N)
    (hd : d < 2 * N) :
    bracket (bil N a b) (bil N c d) =
      (if b = c then (2 : ℂ) else 0) • bil N a d - (if a = c then (2 : ℂ) else 0) • bil N b d
        + (if b = d then (2 : ℂ) else 0) • bil N c a
        - (if a = d then (2 : ℂ) else 0) • bil N c b :=
  bracket_mul_mul _ _ _ _ _ _ _ _ (maj_anticommutator hb hc) (maj_anticommutator ha hc)
    (maj_anticommutator hb hd) (maj_anticommutator ha hd)

/-- The commutator of one product with all products at index distance `k` that start in `I`.
At most four terms survive: those that share exactly one index with the product. -/
theorem bracket_bil_sum (I : Finset ℕ) {a b : ℕ} (k : ℕ) (ha : a < 2 * N) (hb : b < 2 * N)
    (hI : ∀ x ∈ I, x + k < 2 * N) :
    bracket (bil N a b) (∑ x ∈ I, bil N x (x + k)) =
      (if b ∈ I then (2 : ℂ) • bil N a (b + k) else 0)
        - (if a ∈ I then (2 : ℂ) • bil N b (a + k) else 0)
        + (if k ≤ b ∧ b - k ∈ I then (2 : ℂ) • bil N (b - k) a else 0)
        - (if k ≤ a ∧ a - k ∈ I then (2 : ℂ) • bil N (a - k) b else 0) := by
  have first (y : ℕ) (f : ℕ → Op (Fin 2) (Fin N)) :
      ∑ x ∈ I, (if y = x then (2 : ℂ) else 0) • f x = if y ∈ I then (2 : ℂ) • f y else 0 := by
    simp only [ite_smul, zero_smul, sum_ite_eq]
  have second (y : ℕ) (f : ℕ → Op (Fin 2) (Fin N)) :
      ∑ x ∈ I, (if y = x + k then (2 : ℂ) else 0) • f x =
        if k ≤ y ∧ y - k ∈ I then (2 : ℂ) • f (y - k) else 0 := by
    split_ifs with h
    · rw [sum_eq_single (y - k)]
      · rw [ite_eq_left (by omega)]
      · intro x _ hx
        rw [ite_eq_right (by omega), zero_smul]
      · intro h'
        exact absurd h.2 h'
    · apply sum_eq_zero
      intro x hx
      have ne : y ≠ x + k := by
        rintro rfl
        exact h ⟨Nat.le_add_left k x, by simpa using hx⟩
      rw [ite_eq_right ne, zero_smul]
  rw [bracket_sum_right, sum_congr rfl fun x hx => bracket_bil ha hb
    (lt_of_le_of_lt (Nat.le_add_right x k) (hI x hx)) (hI x hx)]
  rw [sum_sub_distrib, sum_add_distrib, sum_sub_distrib, first b (fun x => bil N a (x + k)),
    first a (fun x => bil N b (x + k)), second b (fun x => bil N x a),
    second a (fun x => bil N x b)]

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.IsingTransverse
