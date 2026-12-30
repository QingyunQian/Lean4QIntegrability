module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.MotzkinMoves
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.MotzkinDensity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Reading the four moves from a triangular system

The hopping coefficient r is the only pivot. The mixed second
difference of the diagonal only sees the longitudinal coupling a.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
open Lean4QIntegrability.SpinOneNearestNeighbor

namespace Vertex

theorem left (w : Vertex) (hr : w.r ≠ 0) : Moves w.bond := by
  have c := cut_access w.bond
  have x : Access w.bond (arrow 3) := (c 1 2).normalize hr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cut, block, bond, act, arrow])
  have y : Access w.bond (arrow 2) := (c 2 1).normalize hr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cut, block, bond, act, arrow])
  constructor
  intro n
  fin_cases n
  · apply ((c 1 0).sub (y.smul w.q)).normalize hr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cut, block, bond, act, arrow]
  · apply ((c 0 1).sub (x.smul w.q)).normalize hr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cut, block, bond, act, arrow]
  · exact y
  · exact x

theorem right (w : Vertex) (hr : w.r ≠ 0) : Moves (mirror w.bond) := by
  have c := cut_access (mirror w.bond)
  have x : Access (mirror w.bond) (arrow 1) := (c 0 1).normalize hr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cut, block, mirror, bond, act, arrow])
  have y : Access (mirror w.bond) (arrow 0) := (c 1 0).normalize hr (by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cut, block, mirror, bond, act, arrow])
  constructor
  intro n
  fin_cases n
  · exact y
  · exact x
  · apply ((c 2 1).sub (y.smul w.q)).normalize hr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cut, block, mirror, bond, act, arrow]
  · apply ((c 1 2).sub (x.smul w.q)).normalize hr
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cut, block, mirror, bond, act, arrow]

end Vertex

theorem both {r q a b c h : ℝ} (hr : r ≠ 0) (ha : a ≠ 0) :
    Both (density r q a b c h).bond := by
  let w := density r q a b c h
  have n : w.r ≠ 0 := Complex.ofReal_ne_zero.mpr hr
  refine ⟨w.left n, w.right n, ?_⟩
  intro eq
  simp [cut, block, mirror, Vertex.bond, Vertex.act, density] at eq
  apply Complex.ofReal_ne_zero.mpr ha
  linear_combination eq / 4

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Motzkin
