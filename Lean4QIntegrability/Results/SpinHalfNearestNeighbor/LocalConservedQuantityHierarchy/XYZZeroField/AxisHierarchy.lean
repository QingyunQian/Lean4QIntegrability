module

import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Lemmas
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.PauliFront
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.Hierarchy

/-! A physical Hermitian hierarchy at every active size in a regular
principal - axis chart of the zero - field XYZ parameters. -/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open XXZAxialField (hermitianComponent hermitianComponent_notMem hermitianComponent_isHermitian)
noncomputable section

theorem standard_satisfies (p : Parameters) (x y t : ℝ) (shape : p.J = Matrix.diagonal ![x, y, t])
    (field : p.b = 0) (hx : x ≠ 0) (hy : y ≠ 0) (ht : t ≠ 0) (chart : x + y ≠ 0) :
    Satisfies (periodic.family p) := by
  classical
  let g := (x - y) / (x + y)
  let z := 2 * t / (x + y)
  have pair : (x + y) * g = x - y := by dsimp [g]; field_simp
  have axial : (x + y) * z = 2 * t := by dsimp [z]; field_simp
  have plus : 1 + g ≠ 0 := by
    intro h
    apply hx
    linear_combination ((x + y) * h - pair) / 2
  have minus : 1 - g ≠ 0 := by
    intro h
    apply hy
    linear_combination ((x + y) * h + pair) / 2
  have generic : g ^ 2 ≠ 1 := fun e => (mul_ne_zero plus minus) (by nlinarith)
  have nz : z ≠ 0 := by dsimp [z]; exact div_ne_zero (mul_ne_zero (by norm_num) ht) chart
  have two : EventualRangeBound (periodic.family p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  have finite : ∃ t, EventualRangeBound (periodic.family p) t := ⟨2, two⟩
  have least := Nat.find_min' finite two
  refine ⟨Nat.find finite, ⟨Nat.find_spec finite, fun _ hs => Nat.find_min finite hs⟩,
    fun a => a + 2, fun a => 2 * (a + 2), (show Nat.find finite < 3 by omega),
    fun a _ => ⟨Nat.add_lt_add_right (Nat.lt_succ_self a) 2, le_rfl⟩, fun N hN => ?_⟩
  have size : 2 ≤ N := hN
  have pos : 0 < N := by omega
  let A := coefficientAlgebra g z N
  have algebra : IsMulCommutative A := algebra_commutative g z generic nz N
  have pairwise {v w : Op Spin (Fin N)} (hv : v ∈ A) (hw : w ∈ A) : Commute v w :=
    isMulCommutative_iff_of_setLike.mp algebra v hv w hw
  have Hmem : hamiltonian .periodic p N ∈ A :=
    hamiltonian_mem p x y t shape field g z (by exact_mod_cast pair) (by exact_mod_cast axial) size
  have choosePhase (a : Available (fun j => 2 * (j + 2)) N) : ∃ phase : ℂ,
      hermitianComponent (charge g z pos a.val) phase ∉ Chain.rangeLE Spin .periodic N (a.val + 1) := by
    have room := a.2.2
    have front := charge_not_shorter (g : ℂ) z (by exact_mod_cast plus) (by exact_mod_cast minus) room
    rcases hermitianComponent_notMem _ _ front with h | h
    · exact ⟨1,h⟩
    · exact ⟨Complex.I,h⟩
  choose phase outside using choosePhase
  let Q (a : Available (fun j => 2 * (j + 2)) N) := hermitianComponent (charge g z pos a.val) (phase a)
  have mem (a) : Q a ∈ A := by
    have c := A.smul_mem (charge_mem g z pos a.val) (phase a)
    exact A.add_mem c (A.star_mem' c)
  refine ⟨Q, fun a => ?_, fun a b => pairwise (mem a) (mem b)⟩
  have room : 2 * (a.val + 2) ≤ N := a.2.2
  have bound : a.val + 2 ≤ N := by omega
  have localQ : charge g z pos a.val ∈ Chain.rangeLE Spin .periodic N (a.val + 2) := by
    rw [charge_eq_sum g z bound]
    exact Chain.translationSum_mem_rangeLE bound le_rfl _
  have scaled := Submodule.smul_mem _ (phase a) localQ
  exact ⟨hermitianComponent_isHermitian _ _, ⟨Submodule.add_mem _ scaled (XXX.adjoint_local scaled),
    pairwise Hmem (mem a)⟩, outside a⟩

end
end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField
