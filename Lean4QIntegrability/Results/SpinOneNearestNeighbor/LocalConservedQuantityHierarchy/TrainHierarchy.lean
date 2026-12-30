module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.TrainJoint
public import Lean4QIntegrability.Models.SpinOneNearestNeighbor.Lemmas
public import Lean4QIntegrability.Criteria.LocalConservedQuantityHierarchy.Basic
import Mathlib.Tactic.Module
import Mathlib.Tactic.NormNum

/-!
# From a normal polynomial transfer to a hierarchy

At each order at least one of the two Hermitian components retains
the strict range. Joint commutation with adjoints allows these
choices independently for all orders on the same ring.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train

open Lean4QIntegrability.SpinOneNearestNeighbor
open Lean4QIntegrability.LocalConservedQuantityHierarchy
open PowerSeries

noncomputable section

private theorem adjoint_local {b : Boundary} {N k : ℕ} {A : Op Site (Fin N)}
    (bounded : A ∈ Chain.rangeLE Site b N k) : A.conjTranspose ∈ Chain.rangeLE Site b N k := by
  induction bounded using Submodule.span_induction with
  | mem M mem =>
    rcases mem with rfl | ⟨m, hm, hk, j, hj, B, rfl⟩
    · simpa only [Matrix.conjTranspose_one] using (Chain.one_mem_rangeLE (B := Site) (b := b) (N := N) (k := k))
    · rw [Op.embed_conjTranspose]
      exact Chain.embed_shift_mem_rangeLE hm hk hj _
  | zero => simp
  | add _ _ _ _ ih ih' =>
    rw [Matrix.conjTranspose_add]
    exact Submodule.add_mem _ ih ih'
  | smul a _ _ ih =>
    rw [Matrix.conjTranspose_smul]
    exact Submodule.smul_mem _ _ ih

private theorem commute_adjoints {N : ℕ} {A B : Endo N} (h : Commute A B) :
    Commute A.conjTranspose B.conjTranspose := by
  unfold Commute SemiconjBy at *
  simpa only [Matrix.conjTranspose_mul] using congrArg Matrix.conjTranspose h.symm


def component {N : ℕ} (A : Endo N) (a : ℂ) := a • A + (a • A).conjTranspose

theorem component_strict {N k : ℕ} (A : Endo N)
    (active : A ∉ Chain.rangeLE Site .periodic N k) :
    ∃ a : ℂ, component A a ∉ Chain.rangeLE Site .periodic N k := by
  by_contra! all
  have x := all 1
  have y := all Complex.I
  have eq : A = (2 : ℂ)⁻¹ • (component A 1 - Complex.I • component A Complex.I) := by
    simp only [component, one_smul, Matrix.conjTranspose_smul, smul_add, smul_smul,
      Complex.star_def, Complex.conj_I, mul_neg, Complex.I_mul_I]
    module
  exact active (eq.symm ▸ Submodule.smul_mem _ (2 : ℂ)⁻¹
    (Submodule.sub_mem _ x (Submodule.smul_mem _ Complex.I y)))

/-- Only the active coefficients are used in the hierarchy. -/
structure Compatible (P : Gate) : Prop where
  joint : ∀ {m j k : ℕ}, j + 2 ≤ m + 1 → k + 2 ≤ m + 1 →
    Commute (localTerm P m j) (localTerm P m k)
  adjoint : ∀ {m j k : ℕ}, j + 2 ≤ m + 1 → k + 2 ≤ m + 1 →
    Commute (localTerm P m j) (localTerm P m k).conjTranspose

variable {P : Gate} (reg : regular P) (ok : Compatible P)

theorem Normal.compatible (h : Normal P) (r : regular P) : Compatible P :=
  ⟨fun a b => local_joint r h a b, fun a b => local_star r h a b⟩

include ok in
theorem components {m n k : ℕ} (hn : n + 2 ≤ m + 1) (hk : k + 2 ≤ m + 1) (a b : ℂ) :
    Commute (component (localTerm P m n) a) (component (localTerm P m k) b) := by
  simp only [component, Matrix.conjTranspose_smul]
  apply Commute.add_left <;> apply Commute.add_right
  · exact ((ok.joint hn hk).smul_left a).smul_right b
  · exact ((ok.adjoint hn hk).smul_left a).smul_right _
  · exact ((ok.adjoint hk hn).symm.smul_left _).smul_right b
  · exact ((commute_adjoints (ok.joint hn hk)).smul_left _).smul_right _

include reg ok in
theorem of_compatible (p : Parameters) {u : Bond}
    (strict : HokkyoNonintegrability.IsStrictPart (coeff 1 (series P)) u)
    (inj : HokkyoNonintegrability.InjectiveInteraction u)
    (ham : ∀ N, ∀ fit : 2 ≤ N, ∃ x y : ℂ, hamiltonian .periodic p N =
      x • Chain.translationSum .periodic fit (coeff 1 (series P)) + y • (1 : Endo N)) :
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
    · have h : Commute (localTerm P m a.val) (hamiltonian .periodic p (m + 1)) := by
        obtain ⟨x,y,e⟩ := ham _ size
        rw [e, ← total_zero reg (dot_zero P) size]
        exact ((ok.joint (j := a.val) (k := 0) (m := m) (by omega)
          size).smul_right x).add_right ((Commute.one_right _).smul_right y)
      have adj := commute_adjoints h
      rw [(hamiltonian_isHermitian .periodic p (m + 1)).eq] at adj
      change Commute (hamiltonian .periodic p (m + 1)) (component (localTerm P m a.val) z)
      rw [component, Matrix.conjTranspose_smul]
      exact ((h.smul_left z).add_left (adj.smul_left _)).symm
  · have ra : 2 * (a.val + 2) ≤ m + 1 := a.2.2
    have rc : 2 * (c.val + 2) ≤ m + 1 := c.2.2
    exact components ok (by omega) (by omega) _ _

include reg in
theorem hierarchy (normal : Normal P) (p : Parameters) {u : Bond}
    (strict : HokkyoNonintegrability.IsStrictPart (coeff 1 (series P)) u)
    (inj : HokkyoNonintegrability.InjectiveInteraction u)
    (ham : ∀ N, ∀ fit : 2 ≤ N, ∃ x y : ℂ, hamiltonian .periodic p N =
      x • Chain.translationSum .periodic fit (coeff 1 (series P)) + y • (1 : Endo N)) :
    Satisfies (periodic.family p) :=
  of_compatible reg (normal.compatible reg) p strict inj ham

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.LocalConservedQuantityHierarchy.Train
