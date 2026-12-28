module

public import Lean4QIntegrability.Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenFree
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.ChiralFullRankAxial.RealFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenMajorana
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.OpenSklyanin.OpenAxisHierarchy
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XXZAxialField.PhysicalTransfer
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.XYZZeroField.RealFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OpenFullRank
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OrientedFrame
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
import Mathlib.Tactic.FinCases

/-! Open free-end commuting local conserved quantity hierarchies for all four interacting
full-rank integrable subdomains of `SpinHalfNearestNeighbor`:
* `xyzZeroField`,
* `xxx`,
* `xxzAxialField`, and
* `chiralFullRankAxial`.

All four are derived from the single formal-power-series open eight-vertex Sklyanin
engine in `OpenSklyanin/`, with exact charge ranges `4, 6, 8, ...` and thresholds `4a + 4`. -/

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy

open Lean4QIntegrability.SpinHalfNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open OpenSklyanin (openDiag_satisfies chiralAxis_satisfies_openFree)
open OpenMajorana (satisfies_openFree_in_oriented_frame)
open NoHigherLocalCharges.SpinFrame (coordinates unit_direction)
open NoHigherLocalCharges.IsingMixed (conj_conj commute_conj)
open XXZAxialField (axisParameters exists_physicalFrame)

private theorem perpendicular_unit (z : Fin 3 → ℝ) :
    ∃ x : Fin 3 → ℝ, x ⬝ᵥ x = 1 ∧ x ⬝ᵥ z = 0 := by
  by_cases h : z 0 = 0
  · exact ⟨![1, 0, 0], by simp [dotProduct, Fin.sum_univ_three],
      by simp [dotProduct, Fin.sum_univ_three, h]⟩
  let w : Fin 3 → ℝ := ![-z 1, z 0, 0]
  have hw : w ≠ 0 := fun eq => h (congrFun eq 1)
  have wz : w ⬝ᵥ z = 0 := by simp [w, dotProduct, Fin.sum_univ_three, mul_comm]
  obtain ⟨x, r, hr, wx, xx⟩ := unit_direction w hw
  rw [wx, smul_dotProduct, smul_eq_mul] at wz
  exact ⟨x, xx, (mul_eq_zero.mp wz).resolve_left hr.ne'⟩

private def frameMatrix (x z : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j => ![x, crossProduct z x, z] j i

private theorem oriented_frame_of_unit_pair {x z : Fin 3 → ℝ}
    (xx : x ⬝ᵥ x = 1) (zz : z ⬝ᵥ z = 1) (xz : x ⬝ᵥ z = 0) :
    let O := frameMatrix x z
    O.transpose * O = 1 ∧ O.col 1 = crossProduct (O.col 2) (O.col 0) := by
  let y := crossProduct z x
  have zx : z ⬝ᵥ x = 0 := by rwa [dotProduct_comm]
  have zy : z ⬝ᵥ y = 0 := dot_self_cross _ _
  have xy : x ⬝ᵥ y = 0 := dot_cross_self _ _
  have yz : y ⬝ᵥ z = 0 := by rwa [dotProduct_comm]
  have yx : y ⬝ᵥ x = 0 := by rwa [dotProduct_comm]
  have yy : y ⬝ᵥ y = 1 := by simp [y, cross_dot_cross, zz, xx, zx, xz]
  refine ⟨?_, ?_⟩
  · ext a b
    change dotProduct (![x, y, z] a) (![x, y, z] b) = (1 : Matrix (Fin 3) (Fin 3) ℝ) a b
    fin_cases a <;> fin_cases b <;> simp [xx, xy, xz, yx, yy, yz, zx, zy, zz]
  · funext i; rfl

/-- Open free-end zero-field XYZ chains satisfy `LocalConservedQuantityHierarchy`. -/
public theorem openFreeXYZZeroField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.xyzZeroField where
  nonempty := NoHigherLocalCharges.openFreeXYZZeroField.nonempty
  applicable := NoHigherLocalCharges.openFreeXYZZeroField.applicable
  satisfies p hp := by
    obtain ⟨O, x, y, t, horth, horient, hJ, hb, hx, hy, _, hsum⟩ := XYZZeroField.exists_frame p hp
    apply satisfies_openFree_in_oriented_frame p O horth horient
    exact openDiag_satisfies (coordinates p O) x y t 0 hJ
      (by rw [hb]; funext i; fin_cases i <;> rfl) hx hy hsum (Or.inl rfl)

/-- Open free-end isotropic XXX chains in an arbitrary uniform field satisfy
`LocalConservedQuantityHierarchy`. -/
public theorem openFreeXXX :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.xxx where
  nonempty := NoHigherLocalCharges.openFreeXXX.nonempty
  applicable := NoHigherLocalCharges.openFreeXXX.applicable
  satisfies p hp := by
    obtain ⟨a, ha, hJ⟩ := (full_rank_scalar_iff p).mp hp
    by_cases hb0 : p.b = 0
    · exact openDiag_satisfies p a a a 0
        (by rw [hJ]; ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal])
        (by rw [hb0]; funext i; fin_cases i <;> rfl) ha ha
        (fun h => ha (by linarith)) (Or.inr rfl)
    · obtain ⟨z, rb, _, hbz, zz⟩ := unit_direction p.b hb0
      obtain ⟨x, xx, xz⟩ := perpendicular_unit z
      let O := frameMatrix x z
      obtain ⟨horth, horient⟩ := oriented_frame_of_unit_pair xx zz xz
      apply satisfies_openFree_in_oriented_frame p O horth horient
      have hJO : (coordinates p O).J = Matrix.diagonal ![a, a, a] := by
        change O.transpose * p.J * O = _
        rw [hJ, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, horth]
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.diagonal]
      have hbO : (coordinates p O).b = ![0, 0, rb] := by
        funext i
        change O.col i ⬝ᵥ p.b = ![0, 0, rb] i
        rw [hbz, dotProduct_smul, smul_eq_mul]
        have hcol2 : O.col 2 = z := by funext k; rfl
        have di : O.col i ⬝ᵥ z = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 := by
          have hi2 : O.col i ⬝ᵥ O.col 2 = (1 : Matrix (Fin 3) (Fin 3) ℝ) i 2 :=
            congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i 2) horth
          simpa [hcol2] using hi2
        rw [di]
        fin_cases i <;> simp [Matrix.one_apply]
      exact openDiag_satisfies (coordinates p O) a a a rb hJO hbO ha ha
        (fun h => ha (by linarith)) (Or.inr rfl)

/-- Open free-end XXZ chains with axial field satisfy `LocalConservedQuantityHierarchy`. -/
public theorem openFreeXXZAxialField :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.xxzAxialField where
  nonempty := NoHigherLocalCharges.openFreeXXZAxialField.nonempty
  applicable := NoHigherLocalCharges.openFreeXXZAxialField.applicable
  satisfies p hp := by
    obtain ⟨f⟩ := exists_physicalFrame p hp
    let axis := axisParameters f.planar f.axial f.fieldStrength
    have inAxis : Satisfies (openFree.family axis) :=
      openDiag_satisfies axis f.planar f.planar f.axial f.fieldStrength rfl rfl
        f.planar_ne_zero f.planar_ne_zero (fun h => f.planar_ne_zero (by linarith)) (Or.inr rfl)
    have hrange (s : ℕ) : EventualRangeBound (openFree.family p) s ↔
        EventualRangeBound (openFree.family axis) s := by
      have mem (N : ℕ) : hamiltonian .openFree p N ∈ Chain.rangeLE (Fin 2) .openFree N s ↔
          hamiltonian .openFree axis N ∈ Chain.rangeLE (Fin 2) .openFree N s := by
        rw [← f.transport_hamiltonian .openFree N]
        exact f.transport_mem_range_iff _
      constructor <;> rintro ⟨B, hB⟩
      · exact ⟨B, fun N hN hBN => (mem N).mp (hB N hN hBN)⟩
      · exact ⟨B, fun N hN hBN => (mem N).mpr (hB N hN hBN)⟩
    obtain ⟨r, hr, size, threshold, first, grow, charges⟩ := inAxis
    refine ⟨r, ⟨(hrange r).mpr hr.1, fun s hs h => hr.2 s hs ((hrange s).mp h)⟩,
      size, threshold, first, grow, fun N hN => ?_⟩
    obtain ⟨Q, hQ, hcomm⟩ := charges N hN
    refine ⟨fun a => f.transport (Q a), fun a => ?_, fun a c => commute_conj f.involution (hcomm a c)⟩
    obtain ⟨hherm, ⟨hloc, hch⟩, hout⟩ := hQ a
    refine ⟨(f.transport_adjoint (Q a)).trans (congrArg f.transport hherm.eq),
      ⟨(f.transport_mem_range_iff _).mpr hloc, ?_⟩,
      fun h => hout ((f.transport_mem_range_iff _).mp h)⟩
    change Commute (hamiltonian .openFree p N) (f.transport (Q a))
    rw [← f.transport_hamiltonian .openFree N]
    exact commute_conj f.involution hch

/-- Open free-end normal full-rank nonsymmetric chains with axial field satisfy
`LocalConservedQuantityHierarchy`. -/
public theorem openFreeChiralFullRankAxial :
    Tasks.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy.openFree.chiralFullRankAxial where
  nonempty := NoHigherLocalCharges.openFreeChiralFullRankAxial.nonempty
  applicable := NoHigherLocalCharges.openFreeChiralFullRankAxial.applicable
  satisfies p hp := by
    obtain ⟨O, x, d, K, b, horth, horient, hd, hcoord⟩ := ChiralFullRankAxial.exists_frame p hp
    apply satisfies_openFree_in_oriented_frame p O horth horient
    rw [hcoord]
    exact chiralAxis_satisfies_openFree x d K b hd

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.LocalConservedQuantityHierarchy
