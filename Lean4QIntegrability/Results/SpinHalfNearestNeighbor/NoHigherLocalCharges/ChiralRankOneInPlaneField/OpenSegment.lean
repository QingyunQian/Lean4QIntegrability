module

public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.UniqueContinuation

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOneOpen

/-- Eigenvalue of the right exchange axis on a single-spin configuration. -/
def spinSign : Bool → ℝ
  | true => 1
  | false => -1

/-- The missing spin to the right of an open segment contributes zero to the exchange. -/
def nextSign {m : ℕ} (x : Configuration m) (i : Fin m) : ℝ :=
  if hi : i.val + 1 < m then spinSign (x ⟨i.val + 1, hi⟩) else 0

/-- Matrix element for flipping spin `i` in the right-axis eigenbasis.
The left axis is `c Z + d X` in this basis, and the geometric normal is `-Y`. -/
def amplitude {m : ℕ} (s g d : ℝ) (x : Configuration m) (i : Fin m) : ℂ :=
  ↑(d * (s + nextSign x i)) - ↑(g * spinSign (x i)) * Complex.I

/-- Open segment with exchange `(c Z + d X) ⊗ Z` and field
`s(c Z + d X) + t Z - g Y`, written in spin configurations. -/
noncomputable def openHamiltonian {m : ℕ} (s t g c d : ℝ) :
    Matrix (Configuration m) (Configuration m) ℂ := fun x y =>
  if x = y then ↑(∑ i, spinSign (y i) * (s * c + t + c * nextSign y i)) else
    ∑ i, if x = flip y i then amplitude s g d y i else 0

private theorem flip_ne {m : ℕ} (x : Configuration m) (i : Fin m) : flip x i ≠ x := by
  intro h
  have eq := congrFun h i
  simp [flip] at eq

private theorem flip_injective {m : ℕ} (x : Configuration m) :
    Function.Injective (flip x) := by
  intro i j h
  by_contra ne
  have eq := congrFun h i
  simp [flip, Function.update_of_ne ne] at eq

theorem entry_of_two_changes {m : ℕ} (s t g c d : ℝ) (x y : Configuration m)
    (i j : Fin m) (hi : x i ≠ y i) (hj : x j ≠ y j) (ne : i ≠ j) :
    openHamiltonian s t g c d x y = 0 := by
  classical
  have xy : x ≠ y := fun e => hi (congrFun e i)
  simp only [openHamiltonian, ite_false, xy]
  apply Finset.sum_eq_zero
  intro a _
  apply ite_eq_right_iff.mpr
  intro eq
  exfalso
  by_cases ia : i = a
  · have ja : j ≠ a := fun e => ne (ia.trans e.symm)
    exact hj (by rw [eq]; exact Function.update_of_ne ja _ _)
  · exact hi (by rw [eq]; exact Function.update_of_ne ia _ _)

theorem entry_flip {m : ℕ} (s t g c d : ℝ) (x : Configuration m) (i : Fin m) :
    openHamiltonian s t g c d (flip x i) x = amplitude s g d x i := by
  classical
  simp only [openHamiltonian, flip_ne, ite_false]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ ne
    simp [show flip x i ≠ flip x j from fun h => ne (flip_injective x h).symm]
  · simp

private theorem amplitude_ne {m : ℕ} (pinned : Bool) (g d : ℝ) (hd : d ≠ 0)
    (x : Configuration m) (i : Fin m)
    (next : ∀ j : Fin m, j.val = i.val + 1 → x j ≠ pinned) :
    amplitude (-spinSign pinned) g d x i ≠ 0 := by
  intro zero
  have realPart := congrArg Complex.re zero
  simp [amplitude] at realPart
  have nz : -spinSign pinned + nextSign x i ≠ 0 := by
    unfold nextSign
    split
    next h =>
      have diff := next ⟨i.val + 1, h⟩ rfl
      cases pinned <;> cases hx : x ⟨i.val + 1, h⟩ <;> simp_all [spinSign]
    next => cases pinned <;> norm_num [spinSign]
  exact realPart.elim hd nz

/-- At either resonant field component, commutation and support on the pinned
first-spin sector imply vanishing on every nonempty open segment. -/
theorem eq_zero_of_open_pin {m : ℕ} (nonempty : 0 < m) (pinned : Bool)
    (t g c d : ℝ) (hd : d ≠ 0)
    (Q : Matrix (Configuration m) (Configuration m) ℂ)
    (comm : openHamiltonian (-spinSign pinned) t g c d * Q =
      Q * openHamiltonian (-spinSign pinned) t g c d)
    (first : ∀ x, x ⟨0, nonempty⟩ ≠ pinned → ∀ y, Q x y = 0) : Q = 0 := by
  apply eq_zero_of_pinned_first nonempty pinned _ Q comm (entry_of_two_changes _ _ _ _ _) _ first
  intro x i next
  rw [entry_flip]
  exact amplitude_ne pinned g d hd x i next

/-- Right exchange axis at an arbitrary open-segment site. -/
noncomputable def axis {m : ℕ} (i : Fin m) : Matrix (Configuration m) (Configuration m) ℂ :=
  Matrix.diagonal fun x => (spinSign (x i) : ℂ)

private theorem resonant_pin {m : ℕ} (i : Fin m) (pinned : Bool)
    (Q : Matrix (Configuration m) (Configuration m) ℂ)
    (row : ∀ x y, (↑(spinSign (x i) + spinSign (y i) + 2 * (-spinSign pinned)) : ℂ) * Q x y = 0)
    (x : Configuration m) (outside : x i ≠ pinned) (y : Configuration m) : Q x y = 0 := by
  apply (mul_eq_zero.mp (row x y)).resolve_left
  intro zero
  have realZero := Complex.ofReal_eq_zero.mp zero
  cases pinned <;> cases hx : x i <;> cases hy : y i <;> simp_all [spinSign] <;> norm_num at realZero

/-- Open-segment equations from the reverse endpoint tensor have only the zero
solution whenever the field component along the left exchange axis is nonzero.
The last-site anticommutator is unnecessary. -/
theorem eq_zero_of_open_equations {m : ℕ} (nonempty : 0 < m)
    (s t g c d : ℝ) (hs : s ≠ 0) (hd : d ≠ 0)
    (Q : Matrix (Configuration m) (Configuration m) ℂ)
    (comm : openHamiltonian s t g c d * Q = Q * openHamiltonian s t g c d)
    (boundary : axis ⟨0, nonempty⟩ * Q + Q * axis ⟨0, nonempty⟩ = ((-2 * s : ℝ) : ℂ) • Q) :
    Q = 0 := by
  let i : Fin m := ⟨0, nonempty⟩
  have row : ∀ x y, (↑(spinSign (x i) + spinSign (y i) + 2 * s) : ℂ) * Q x y = 0 := by
    intro x y
    have entry := congrArg (fun (A : Matrix (Configuration m) (Configuration m) ℂ) => A x y) boundary
    change (axis i * Q + Q * axis i) x y = _ at entry
    simp only [axis, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
      Matrix.smul_apply, smul_eq_mul] at entry
    push_cast at entry ⊢
    linear_combination entry
  by_cases sp : s = 1
  · have eq : s = -spinSign false := by simpa [spinSign] using sp
    rw [eq] at comm row
    exact eq_zero_of_open_pin nonempty false t g c d hd Q comm (resonant_pin i false Q row)
  by_cases sm : s = -1
  · have eq : s = -spinSign true := by simpa [spinSign] using sm
    rw [eq] at comm row
    exact eq_zero_of_open_pin nonempty true t g c d hd Q comm (resonant_pin i true Q row)
  ext x y
  apply (mul_eq_zero.mp (row x y)).resolve_left
  intro zero
  have realZero := Complex.ofReal_eq_zero.mp zero
  cases hx : x i <;> cases hy : y i <;> simp [hx, hy, spinSign] at realZero <;> grind

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOneOpen
