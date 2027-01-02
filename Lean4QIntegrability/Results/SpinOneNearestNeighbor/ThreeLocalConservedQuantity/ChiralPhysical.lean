module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.ChiralGeometry
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module
import Mathlib.Tactic.FinCases

/-!
# Identification of all clock couplings in the spin-one basis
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

open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site commute_site_embed)
open Super (front_left back_right tail_right front_push back_push interchange off map_br
  back init shift_left shift_right total comm_total plus_total neg_total zero_total scalar_total)
open Super (front_zero)

open Lean4QIntegrability.SpinOneNearestNeighbor
open Results.SpinOneNearestNeighbor.ReshetikhinCondition (splitBond splitBond_generates split_entry)

def weight (z w : ℝ) : Site → ℂ := ![(w : ℂ) + z,-2 * (w : ℂ), (w : ℂ) - z]

def forward (r u v : ℝ) := (r : ℂ) * ((u : ℂ) + Complex.I * v)
def backward (r u v : ℝ) := (r : ℂ) * ((u : ℂ) - Complex.I * v)

set_option maxHeartbeats 3200000 in
-- Expand all 81 matrix entries in the original spin basis.
theorem physical (p₀ : Parameters) {r u v z w : ℝ}
    (hk : p₀.K = r • (u • clockSymm + v • clockSkew))
    (hv : p₀.v = diagonalField z w) :
    splitBond p₀ = (1 / 2 : ℂ) • h (weight z w) + K (forward r u v) (backward r u v) := by
  have sq : spinAmplitude ^ 2 = (1 / 2 : ℂ) := by
    rw [spinAmplitude, div_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  ext s t
  rw [split_entry, hk, hv, bondCoeff_rows, spinEntry_table]
  simp only [h, V, K, field, cycle, act, Op.site, Op.tensor_apply,
    Fin.prod_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]
  generalize s 0 = i, s 1 = k, t 0 = j, t 1 = l
  fin_cases i <;> fin_cases j <;>
    norm_num [siteCoeff, spinEntry_table, clockSymm, clockSkew, clockP, clockQ, Matrix.vecMulVec,
      diagonalField, Matrix.smul_apply, spinAmplitude_inv, div_eq_mul_inv] <;>
    fin_cases k <;> fin_cases l <;>
    norm_num [up, down, weight, forward, backward, Matrix.vecHead, Matrix.vecTail, spinAmplitude_inv,
      div_eq_mul_inv] <;> ring_nf <;> norm_num [sq, Complex.I_sq] <;> ring

theorem ham (p₀ : Parameters) {r u v z w : ℝ}
    (hk : p₀.K = r • (u • clockSymm + v • clockSkew))
    (hv : p₀.v = diagonalField z w) {N : ℕ} (room : 3 ≤ N) :
    hamiltonian .periodic p₀ N = A (weight z w) (by omega : 2 ≤ N) +
      B (forward r u v) (backward r u v) (by omega : 2 ≤ N) := by
  have e : total (by omega : 2 ≤ N) (splitBond p₀) = hamiltonian .periodic p₀ N :=
    (splitBond_generates p₀).2 N (show 2 ≤ N by omega) (by omega)
  rw [← e, physical p₀ hk hv, plus_total, scalar_total, h, plus_total, same_sites _ room, A, B]
  module

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.ThreeLocalConservedQuantity.Chiral
