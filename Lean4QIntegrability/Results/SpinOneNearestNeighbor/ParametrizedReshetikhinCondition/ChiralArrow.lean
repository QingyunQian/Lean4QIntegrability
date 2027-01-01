module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralGeometry
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# A local two-site test for a moving chiral coupling
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral

open Lean4QIntegrability.Results.SpinOneNearestNeighbor.RegularTwoParameterRMatrix
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Onsager
open Lean4QIntegrability.ReshetikhinCondition (leftBond rightBond)
open Train (Site Endo Config front tail emb)
open Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
open Subwindow (within)
attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

open Clock (cycle act up down)
open Lean4QIntegrability.Results.SpinOneNearestNeighbor.ReshetikhinCondition.Axial
open scoped Matrix
open Super (x xsq fp fm middle mark apply_cycle ud du uu dd cycle_comm)

namespace Parametric

open Columns

def dx (f : Site → ℂ) (i : Site) := f (up i) - f i
def z (f : Site → ℂ) (i : Site) := f (down i)

def Test (f g : Site → ℂ) (b c u d : ℂ) (i : Site) :=
  b * (dx f i)^2 + 3 * c^2 * z f i +
    2 * Complex.I * (u * dx f i - b * dx g i) = 6 * b * d

def residual (X Y K L U V : Bond) :=
  ⁅K,⁅K,Y-X⁆⁆ + ⁅X,⁅X,K⁆⁆ - ⁅Y,⁅Y,K⁆⁆ +
  (2*Complex.I) • (⁅K,U+V⁆ - ⁅L,X+Y⁆)

theorem site_mul (f : Site → ℂ) (i j : Site) :
    V f 0 *ᵥ pair i j = f i • pair i j ∧ V f 1 *ᵥ pair i j = f j • pair i j := by
  constructor <;> funext s <;>
    rw [pot, Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul, pair_apply] <;>
    split_ifs with h <;> simp_all

theorem zero_sum {f : Site → ℂ} (l : f 0 + f 1 + f 2 = 0) (i : Site) :
    f i + f (up i) + f (down i) = 0 := by
  fin_cases i <;> simp [up,down] <;> linear_combination l

theorem first (b c : ℂ) (f : Site → ℂ) (l : f 0 + f 1 + f 2 = 0) (i j : Site) :
    ⁅K b c,⁅K b c,V f 1-V f 0⁆⁆ *ᵥ pair i j =
      (6*b*c*(f j-f i)) • pair i j +
      (3*c^2*(f (down i) - f (up j))) • pair (up i) (down j) +
      (3*b^2*(f (up i) - f (down j))) • pair (down i) (up j) := by
  have lt (i j) := (site_mul f i j).1
  have rt (i j) := (site_mul f i j).2
  have t (n) : f (down n) = -f n - f (up n) := by linear_combination zero_sum l n
  simp only [Ring.lie_def, K, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, lt, rt,
    apply_cycle, zero_smul, zero_add, ud, du, uu, dd, t i, t j]
  simp only [smul_add, smul_sub, smul_smul]
  module

theorem moving {b c u v d : ℂ} {f g : Site → ℂ} (l : f 0 + f 1 + f 2 = 0)
    (r : ∀ i, Test f g b c u d i) (s : ∀ i, Test f (-g) c b (-v) d i) :
    residual (V f 0) (V f 1) (K b c) (K u v) (V g 0) (V g 1) =
      (6*b*c) • (V f 1-V f 0) := by
  apply pair_ext
  intro i j
  have lt (t i j) := (site_mul t i j).1
  have rt (t i j) := (site_mul t i j).2
  have h₁ : 3*c^2*(f (down i)-f (up j)) = -(b*(f (up i)-f i)^2 -
      b*(f (down j)-f j)^2 +
      2*Complex.I*(u*(f (up i)-f i+f (down j)-f j) -
        b*(g (up i)-g i+g (down j)-g j))) := by
    have p := r i
    have q := r (down j)
    simp only [Test, dx, z, ud, dd] at p q
    linear_combination p-q
  have h₂ : 3*b^2*(f (up i)-f (down j)) = -(c*(f (down i)-f i)^2 -
      c*(f (up j)-f j)^2 +
      2*Complex.I*(v*(f (down i)-f i+f (up j)-f j) -
        c*(g (down i)-g i+g (up j)-g j))) := by
    have p := s (down i)
    have q := s j
    simp only [Test, dx, z, ud, dd, Pi.neg_apply] at p q
    linear_combination p-q
  rw [residual, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec, first b c f l, h₁, h₂]
  simp only [Ring.lie_def, K, Matrix.sub_mulVec, ← Matrix.mulVec_mulVec, Matrix.add_mulVec,
    Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.smul_mulVec, lt, rt,
    apply_cycle, zero_smul, zero_add, smul_add, smul_sub, smul_smul]
  module

end Parametric

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
