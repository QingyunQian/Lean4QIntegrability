module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Rigidity
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module

/-!
# Traceless tests on the outer endpoints

A block difference annihilates the identity on the endpoint. If all such
differences on a bond are scalar on the inner site, the bond is a sum of two
one-site terms. The normalization uses the last diagonal block.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

abbrev Pair := Fin 2 → Fin 3

def mirror (A : Bond) : Bond :=
  Matrix.of fun s t => A ![s 1,s 0] ![t 1,t 0]

def block (A : Bond) (i j : Fin 3) : Site :=
  Matrix.of fun x y => A ![i,x] ![j,y]

def cut (A : Bond) (i j : Fin 3) : Site :=
  block A i j - if i = j then block A 2 2 else 0

def Lower (A : Bond) : Prop :=
  ∃ X Y : Site, A = Op.site X 0 + Op.site Y 1

theorem cut_apply (A : Bond) (i j x y : Fin 3) :
    cut A i j x y = A ![i,x] ![j,y] - if i = j then A ![2,x] ![2,y] else 0 := by
  by_cases h : i = j <;> simp [cut, block, h]

theorem cut_sub (A B : Bond) (i j : Fin 3) :
    cut (A - B) i j = cut A i j - cut B i j := by
  ext x y
  simp only [cut_apply, Matrix.sub_apply]
  split <;> abel

theorem cut_smul (A : Bond) (c : ℂ) (i j : Fin 3) :
    cut (c • A) i j = c • cut A i j := by
  ext x y
  simp only [cut_apply, Matrix.smul_apply, smul_sub]
  split <;> simp

theorem mirror_sub (A B : Bond) : mirror (A - B) = mirror A - mirror B := by
  ext s t
  rfl

theorem mirror_smul (A : Bond) (c : ℂ) : mirror (c • A) = c • mirror A := by
  ext s t
  rfl

theorem mirror_mirror (A : Bond) : mirror (mirror A) = A := by
  have rep (x : Pair) : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
  ext s t
  exact congrArg₂ A (rep s) (rep t)

theorem Lower.mirror {A : Bond} (h : Lower A) :
    Lower (Axial.mirror A) := by
  obtain ⟨X,Y,rfl⟩ := h
  refine ⟨Y, X, ?_⟩
  ext s t
  simp [Axial.mirror, Op.site, Op.tensor_apply, Fin.prod_univ_two, mul_comm, add_comm]

theorem lower_of_cut (A : Bond) (h : ∀ i j, Scalar (cut A i j)) : Lower A := by
  have spec (i j x y : Fin 3) :
      A ![i,x] ![j,y] = cut A i j 0 0 * (if x = y then 1 else 0) +
        (if i = j then 1 else 0) * A ![2,x] ![2,y] := by
    obtain ⟨c, hc⟩ := h i j
    have e := cut_apply A i j x y
    rw [hc, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul] at e
    rw [hc, Matrix.smul_apply, Matrix.one_apply, ite_eq_left rfl, smul_eq_mul, mul_one, e]
    split <;> simp
  refine ⟨Matrix.of fun i j => cut A i j 0 0, block A 2 2, ?_⟩
  have rep (x : Pair) : ![x 0,x 1] = x := by funext i; fin_cases i <;> rfl
  ext s t
  simpa [Op.site, Op.tensor_apply, Fin.prod_univ_two, block, Matrix.one_apply, rep] using
    spec (s 0) (t 0) (s 1) (t 1)

theorem Lower.scalar {A : Bond} (h : Lower A) (i j : Fin 3) : Scalar (cut A i j) := by
  obtain ⟨X,Y,rfl⟩ := h
  refine ⟨X i j - (if i = j then X 2 2 else 0), ?_⟩
  ext x y
  rw [cut_apply]
  by_cases e : i = j <;> by_cases f : x = y <;>
    simp [Op.site, Op.tensor_apply, Fin.prod_univ_two, e, f]

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
