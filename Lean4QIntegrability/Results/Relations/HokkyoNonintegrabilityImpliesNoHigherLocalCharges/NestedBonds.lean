module

public import Mathlib.Algebra.Lie.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

/-! Expand the internal commutator of a nested string of adjacent bonds. The
internal terms reduce to the two end terms and the three-bond Jacobi identity.
Only disjointness of non-neighboring bonds in the window is used. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
namespace NestedBonds

variable {A : Type*} [LieRing A]

/-- `chain h i n` uses the n + 1 bonds starting at i. -/
def chain (h : ℕ → A) (i : ℕ) : ℕ → A
  | 0 => h i
  | n + 1 => ⁅chain h i n, h (i + n + 1)⁆

/-- All disjoint bonds of the indicated finite window commute. -/
def Separated (h : ℕ → A) (i n : ℕ) : Prop :=
  ∀ a b, i ≤ a → a + 2 ≤ b → b ≤ i + n → ⁅h a, h b⁆ = 0

theorem Separated.sub {h : ℕ → A} {i n j m : ℕ} (sep : Separated h i n)
    (start : i ≤ j) (stop : j + m ≤ i + n) : Separated h j m :=
  fun a b ha hab hb => sep a b (start.trans ha) hab (hb.trans stop)

/-- Reassociate the whole string at the first bond. -/
theorem chain_left {h : ℕ → A} (i n : ℕ) (sep : Separated h i (n + 1)) :
    chain h i (n + 1) = ⁅h i, chain h (i + 1) n⁆ := by
  induction n with
  | zero => simp [chain]
  | succ n ih =>
    rw [chain, ih (sep.sub le_rfl (by omega)), chain]
    have disjoint := sep i (i + (n + 1) + 1) le_rfl (by omega) (by omega)
    rw [lie_lie, disjoint, lie_zero, sub_zero, show i + (n + 1) + 1 = i + 1 + n + 1 by omega]

/-- Contribution of one internal bond to the commutator with the bond sum. -/
def insertion (h : ℕ → A) (i n s : ℕ) : A := ⁅h (i + s), chain h i n⁆

/-- Away from the last two bonds an insertion is the right extension of its
counterpart on the window with the last bond removed. -/
theorem insertion_right {h : ℕ → A} (i n s : ℕ) (before : s < n) (sep : Separated h i (n + 1)) :
    insertion h i (n + 1) s = ⁅insertion h i n s, h (i + n + 1)⁆ := by
  simp only [insertion, chain, leibniz_lie, sep (i + s) (i + n + 1) (by omega) (by omega) (by omega),
    lie_zero, add_zero]

/-- Away from the first two bonds, remove the first bond instead. -/
theorem insertion_left {h : ℕ → A} (i n s : ℕ) (after : 1 ≤ s) (inside : s ≤ n)
    (sep : Separated h i (n + 1)) :
    insertion h i (n + 1) (s + 1) = ⁅h i, insertion h (i + 1) n s⁆ := by
  have far := sep i (i + (s + 1)) le_rfl (by omega) (by omega)
  have rev : ⁅h (i + (s + 1)), h i⁆ = 0 := by rw [← lie_skew, far, neg_zero]
  unfold insertion
  rw [chain_left i n sep, leibniz_lie, rev, zero_lie, zero_add,
    show i + (s + 1) = i + 1 + s by omega]

/-- The middle-bond insertion on three bonds is the mean of two extensions.
The opposite nested-bracket corrections cancel before any locality quotient. -/
theorem insertion_middle {h : ℕ → A} (i : ℕ) (sep : Separated h i 2) :
    insertion h i 2 1 + insertion h i 2 1 =
      ⁅insertion h i 1 1, h (i + 2)⁆ + ⁅h i, insertion h (i + 1) 1 0⁆ := by
  let x := h i
  let y := h (i + 1)
  let z := h (i + 2)
  have far : ⁅x, z⁆ = 0 := sep i (i + 2) le_rfl (by omega) (by omega)
  have reassoc : ⁅⁅x,y⁆,z⁆ = ⁅x,⁅y,z⁆⁆ := by rw [lie_lie, far, lie_zero, sub_zero]
  change ⁅y, ⁅⁅x,y⁆, z⁆⁆ + ⁅y, ⁅⁅x,y⁆, z⁆⁆ = ⁅⁅y, ⁅x,y⁆⁆, z⁆ + ⁅x, ⁅y, ⁅y,z⁆⁆⁆
  conv_lhs => rhs; rw [reassoc, leibniz_lie, ← lie_skew y x, neg_lie]
  rw [leibniz_lie y ⁅x,y⁆ z]
  abel

end NestedBonds
end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
