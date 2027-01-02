module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainField
public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainLadders
import all Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainHierarchy
import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX.SiteSum
import Mathlib.Tactic.Module

/-!
# Hamiltonians commuting with the transported densities

An additional diagonal potential may commute with the entire row even
when it is absent in the first logarithmic derivative. The argument
also applies to scalar shifts and telescoping bond differences.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

noncomputable section
open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.ReshetikhinCondition (IsBondDensity)
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open Lean4QIntegrability.GeneralizedReshetikhinCondition (strictPart)
open Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.XXX (embed_site)
open PowerSeries

variable {P : Gate} (reg : regular P) (ok : Compatible P)

include reg ok in
theorem of_symmetry (p : Parameters) {u : Bond}
    (strict : HokkyoNonintegrability.IsStrictPart (coeff 1 (series P)) u)
    (inj : HokkyoNonintegrability.InjectiveInteraction u)
    (ham : ∀ m k, 2 * (k + 2) ≤ m + 1 →
      Commute (localTerm P m k) (hamiltonian .periodic p (m + 1))) :
    Satisfies (periodic.family p) := by
  classical
  have two : EventualRangeBound (periodic.family p) 2 :=
    ⟨0, fun N _ _ => hamiltonian_mem_rangeLE .periodic p N⟩
  have finite : ∃ t, EventualRangeBound (periodic.family p) t := ⟨2, two⟩
  have least := Nat.find_min' finite two
  refine ⟨Nat.find finite, ⟨Nat.find_spec finite, fun _ hs => Nat.find_min finite hs⟩,
    fun a => a + 2, fun a => 2 * (a + 2), (show Nat.find finite < 3 by omega),
    fun a _ => ⟨Nat.add_lt_add_right (Nat.lt_succ_self a) 2, le_rfl⟩, fun N hN => ?_⟩
  have size : 2 ≤ N := hN
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show N ≠ 0 by omega)
  have active (k : ℕ) (room : 2 * (k + 2) ≤ m + 1) :
      ∃ a : ℂ, component (localTerm P m k) a ∉ Chain.rangeLE Site .periodic (m + 1) (k + 1) :=
    component_strict _ (total_strict reg (dot_zero P) strict inj k room)
  choose phase valid using active
  refine ⟨fun a => component (localTerm P m a.val) (phase a.val a.2.2), fun a => ?_, fun a c => ?_⟩
  · have room : 2 * (a.val + 2) ≤ m + 1 := a.2.2
    have bounded : localTerm P m a.val ∈ Chain.rangeLE Site .periodic (m + 1) (a.val + 2) :=
      total_local _ (by omega)
    let z := phase a.val room
    have scaled := Submodule.smul_mem _ z bounded
    refine ⟨Matrix.isHermitian_add_transpose_self _, ⟨?_, ?_⟩, valid a.val room⟩
    · exact Submodule.add_mem _ scaled (adjoint_local scaled)
    · have h : Commute (localTerm P m a.val) (hamiltonian .periodic p (m + 1)) :=
        ham m a.val room
      have adj := commute_adjoints h
      rw [(hamiltonian_isHermitian .periodic p (m + 1)).eq] at adj
      change Commute (hamiltonian .periodic p (m + 1)) (component (localTerm P m a.val) z)
      rw [component, Matrix.conjTranspose_smul]
      exact ((h.smul_left z).add_left (adj.smul_left _)).symm
  · have ra : 2 * (a.val + 2) ≤ m + 1 := a.2.2
    have rc : 2 * (c.val + 2) ≤ m + 1 := c.2.2
    exact components ok (by omega) (by omega) _ _

theorem of_density (p : Parameters) {A : Bond} (gen : IsBondDensity (periodic.family p) A) (h : Bond) (a b : ℂ)
    (eq : A = a • h + b • (1 : Bond)) (N : ℕ) (fit : 2 ≤ N) :
    ∃ x y : ℂ, hamiltonian .periodic p N =
      x • Chain.translationSum .periodic fit h + y • (1 : Endo N) := by
  have ham : Chain.translationSum .periodic fit A = hamiltonian .periodic p N :=
    gen.2 N fit fit
  refine ⟨a, (N : ℂ) * b, ?_⟩
  rw [← ham, eq, Chain.translationSum, Chain.translationSum]
  change (∑ i : Fin N, Op.embed (Chain.shift i fit) (a • h + b • (1 : Bond))) =
    a • (∑ i : Fin N, Op.embed (Chain.shift i fit) h) + _
  simp only [Op.embed_add, Op.embed_smul, Op.embed_one, Finset.sum_add_distrib,
    ← Finset.smul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  rw [← smul_eq_mul, smul_assoc, Nat.cast_smul_eq_nsmul, smul_comm b N]


include reg ok in
theorem density_hierarchy (p : Parameters) {h A : Bond} (tan : coeff 1 (series P) = h)
    (inj : HokkyoNonintegrability.InjectiveInteraction (strictPart h))
    (gen : IsBondDensity (periodic.family p) A) (x y : ℂ) (eq : A = x • h + y • (1 : Bond)) :
    Satisfies (periodic.family p) := by
  apply of_compatible reg ok p (strict _)
  · rwa [tan]
  · rw [tan]
    exact of_density p gen h x y eq

include reg ok in
theorem field_hierarchy (p : Parameters) {h : Bond} (tan : coeff 1 (series P) = h)
    (inj : HokkyoNonintegrability.InjectiveInteraction (strictPart h))
    (x y : ℂ) (v : Site → ℂ) (symm : ∀ u, Preserves v (specialize P u))
    (gen : IsBondDensity (periodic.family p)
      (x • (h + y • (1 : Bond)) + Op.site (Matrix.diagonal v) 0)) :
    Satisfies (periodic.family p) := by
  apply of_symmetry reg ok p (strict _)
  · rwa [tan]
  intro m k room
  have fit : 2 ≤ m + 1 := by omega
  have e : hamiltonian .periodic p (m + 1) =
      x • localTerm P m 0 + (((m + 1 : ℕ) : ℂ) * (x * y)) • (1 : Endo (m + 1)) +
      field v (m + 1) := by
    have g : Chain.translationSum .periodic fit
        (x • (h + y • (1 : Bond)) + Op.site (Matrix.diagonal v) 0) =
        hamiltonian .periodic p (m + 1) := gen.2 _ fit fit
    rw [← g, localTerm, total_zero reg (dot_zero P) fit, tan]
    simp only [field, Chain.translationSum, Boundary.starts, Op.embed_add, Op.embed_smul,
      Op.embed_one, embed_site, Chain.shift_apply, Fin.val_zero, Chain.offset_zero,
      Finset.sum_add_distrib, ← Finset.smul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ]
    module
  rw [e]
  exact (((ok.joint (j := k) (k := 0) (m := m) (by omega) fit).smul_right x).add_right
    ((Commute.one_right _).smul_right _)).add_right (preserves_local reg symm (by omega))

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
