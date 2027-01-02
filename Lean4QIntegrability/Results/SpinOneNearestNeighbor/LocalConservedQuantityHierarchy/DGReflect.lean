module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainGates
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Abel

/-!
# Reflection of a Dolan–Grady pair

Generators are normalized so that the two nonzero adjoint weights are
1 and -1. The reflection keeps the weight zero part and negates the other
two. We derive the reflected cubic relation using only Jacobi.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager

noncomputable section

variable {M : Type} [LieRing M] [LieAlgebra ℂ M]

def Cubic (x y : M) := ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = ⁅x, y⁆

def reflect (x y : M) := y - ⁅x, ⁅x, y⁆⁆ - ⁅x, ⁅x, y⁆⁆

omit [LieAlgebra ℂ M] in
theorem neg_comm (x y : M) : ⁅y, x⁆ = -⁅x, y⁆ := (lie_skew y x).symm

private theorem mixed {x u v z : M}
    (a : ⁅x, u⁆ = 0) (b : ⁅x, v⁆ = z) (c : ⁅x, z⁆ = v)
    (e : ⁅u + v, ⁅u + v, z⁆⁆ = z) :
    ⁅u - v, ⁅u - v, z⁆⁆ = z := by
  have t : ⁅x, ⁅v, z⁆⁆ = 0 := by rw [leibniz_lie, b, c, lie_self, lie_self, add_zero]
  let f := ⁅u, ⁅u, z⁆⁆ + ⁅v, ⁅v, z⁆⁆
  let g := ⁅u, ⁅v, z⁆⁆
  let h := ⁅v, ⁅u, z⁆⁆
  have df : ⁅x, ⁅x, f⁆⁆ = f := by
    unfold f
    have ext (m : M) : ⁅x, ⁅u, m⁆⁆ = ⁅u, ⁅x, m⁆⁆ := by rw [leibniz_lie, a, zero_lie, zero_add]
    have p : ⁅x, ⁅v, ⁅v, z⁆⁆⁆ = ⁅z, ⁅v, z⁆⁆ := by
      rw [leibniz_lie, b, t, lie_zero, add_zero]
    have q : ⁅x, ⁅z, ⁅v, z⁆⁆⁆ = ⁅v, ⁅v, z⁆⁆ := by
      rw [leibniz_lie, c, t, lie_zero, add_zero]
    simp only [lie_add, p, q, ext, c, b]
  have dg : ⁅x, ⁅x, g⁆⁆ = 0 := by
    unfold g
    rw [leibniz_lie x u, a, zero_lie, t, lie_zero, add_zero, lie_zero]
  have dh : ⁅x, ⁅x, h⁆⁆ = h + h + (h - g) + (h - g) := by
    have l : ⁅z, ⁅u, v⁆⁆ = h - g := by
      rw [leibniz_lie z, neg_comm u z, neg_comm v z, neg_lie, lie_neg,
        neg_comm v ⁅u, z⁆, neg_neg]
      exact (sub_eq_add_neg h g).symm
    unfold h
    rw [leibniz_lie x v, b, leibniz_lie x u, a, zero_lie, zero_add, c, lie_add,
      leibniz_lie x z, c, leibniz_lie x u, a, zero_lie, zero_add, c, l,
      leibniz_lie x v, b, l, leibniz_lie x u, a, zero_lie, zero_add, b]
    unfold h
    abel
  have h₀ : f + g + h = z := by
    rw [← e]
    simp only [f, g, h, lie_add, add_lie]
    abel
  have h₁ := congrArg (fun m : M => ⁅x, ⁅x, m⁆⁆) h₀
  simp only [lie_add, df, dg, dh, c, b] at h₁
  have hg : h = g := by
    linear_combination (norm := module) (1 / 3 : ℂ) • h₁ - (1 / 3 : ℂ) • h₀
  have zh : h = 0 := by
    have e' := dh
    rw [hg, dg] at e'
    rw [hg]
    linear_combination (norm := module) (-1 / 2 : ℂ) • e'
  have zg := hg.symm.trans zh
  rw [zh, zg, add_zero, add_zero] at h₀
  have rhs : ⁅u - v, ⁅u - v, z⁆⁆ = f - g - h := by
    simp only [f, g, h, lie_sub, sub_lie]
    abel
  rw [rhs, zh, zg, sub_zero, sub_zero, h₀]

omit [LieAlgebra ℂ M] in
theorem flip_comm {x y : M} (xy : Cubic x y) : ⁅reflect x y, x⁆ = ⁅x, y⁆ := by
  rw [neg_comm, reflect, lie_sub, lie_sub, show ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = _ from xy]
  abel

omit [LieAlgebra ℂ M] in
theorem same_side {x y : M} (xy : Cubic x y) : Cubic x (reflect x y) := by
  have t := flip_comm xy
  rw [Cubic, neg_comm (reflect x y) x, t, lie_neg, lie_neg,
    show ⁅x, ⁅x, ⁅x, y⁆⁆⁆ = _ from xy]

theorem other_side {x y : M} (xy : Cubic x y) (yx : Cubic y x) :
    Cubic (reflect x y) x := by
  let z := ⁅x, y⁆
  let v := ⁅x, z⁆
  let u := y - v
  have hu : ⁅x, u⁆ = 0 := by rw [show u = y - v from rfl, lie_sub, show ⁅x, v⁆ = ⁅x, y⁆ from xy, sub_self]
  have q : ⁅u + v, ⁅u + v, z⁆⁆ = z := by
    have g : u + v = y := sub_add_cancel _ _
    rw [g, show z = -⁅y, x⁆ from neg_comm y x, lie_neg, lie_neg]
    exact congrArg Neg.neg yx
  rw [Cubic, flip_comm xy]
  exact mixed hu (show ⁅x, v⁆ = z from xy) rfl q

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
