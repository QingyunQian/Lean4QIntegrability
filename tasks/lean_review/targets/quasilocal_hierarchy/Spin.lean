import Lean4QIntegrability.Criteria.QuasilocalHierarchy.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Lean4QIntegrability.Knowledge.Pauli.Locality
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

open Lean4QIntegrability Lean4QIntegrability.QuasilocalHierarchy
namespace ReviewChecks
noncomputable section
open Physical

abbrev Ops (L : ℕ) := Op (Fin 2) (Fin L)
variable {L r n : ℕ} {b : Boundary}

def isZ (w : PauliWord L) : Prop := ∀ i, w i = .I ∨ w i = .Z

def generators (b : Boundary) (L r : ℕ) : Set (Ops L) :=
  {A | ∃ w : PauliWord L, isZ w ∧ w.matrix ∈ Chain.rangeLE (Fin 2) b L r ∧ w.matrix = A}

def zSpace (b : Boundary) (L r : ℕ) := Submodule.span ℝ (generators b L r)

theorem zHermitian {A : Ops L} (h : A ∈ zSpace b L r) : A.IsHermitian := by
  unfold zSpace at h
  induction h using Submodule.span_induction with
  | mem _ h =>
    obtain ⟨w, _, _, rfl⟩ := h
    exact PauliString.toOp_isHermitian w
  | zero => exact Matrix.isHermitian_zero
  | add _ _ _ _ ha hb => exact ha.add hb
  | smul c A _ ha => rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, ha.eq, star_trivial]

theorem zCommute {A B : Ops L} (ha : A ∈ zSpace b L r) (hb : B ∈ zSpace b L r) :
    Commute A B := by
  unfold zSpace at ha hb
  induction ha using Submodule.span_induction with
  | zero => exact Commute.zero_left _
  | add _ _ _ _ hx hy => exact hx.add_left hy
  | smul c _ _ hx => exact hx.smul_left c
  | mem _ h =>
    obtain ⟨u, hu, _, rfl⟩ := h
    induction hb using Submodule.span_induction with
    | zero => exact Commute.zero_right _
    | add _ _ _ _ hx hy => exact hx.add_right hy
    | smul c _ _ hx => exact hx.smul_right c
    | mem _ g =>
      obtain ⟨v, hv, _, rfl⟩ := g
      rw [commute_iff_eq, PauliWord.matrix_mul, PauliWord.matrix_mul]
      have phase : u.phase v = v.phase u := by
        apply Finset.prod_congr rfl
        intro i _
        rcases hu i with h|h <;> rcases hv i with k|k <;> rw [h,k] <;> rfl
      have combine : u.combine v = v.combine u := by
        funext i
        unfold PauliWord.combine
        rcases hu i with h|h <;> rcases hv i with k|k <;> rw [h,k] <;> rfl
      rw [phase, combine]

theorem zLocal : zSpace b L r ≤ (Chain.rangeLE (Fin 2) b L r).restrictScalars ℝ := by
  apply Submodule.span_le.mpr
  rintro A ⟨_, _, h, rfl⟩
  exact h

theorem zIdentity : (1 : Ops L) ∈ zSpace b L r := by
  apply Submodule.subset_span
  exact ⟨fun _ => .I, fun _ => Or.inl rfl, by rw [PauliWord.identity_matrix]; exact
    Chain.one_mem_rangeLE, PauliWord.identity_matrix L⟩

def singleZ (j : Fin L) : PauliWord L := fun i => if i = j then .Z else .I

theorem singleZ_mem (j : Fin L) (hr : 1 ≤ r) :
    (singleZ j).matrix ∈ zSpace b L r := by
  apply Submodule.subset_span
  refine ⟨singleZ j, fun i => by unfold singleZ; split <;> simp, ?_, rfl⟩
  let e := Chain.shift j (show 1 ≤ L from j.pos)
  have he : e 0 = j := Fin.ext (by simp [e, Chain.shift])
  have off (i : Fin L) (h : i ∉ Set.range e) : singleZ j i = .I := by
    have : i ≠ j := by rintro rfl; exact h ⟨0, he⟩
    simp [singleZ, this]
  rw [← PauliWord.embed_matrix e (singleZ j ∘ e) _ (fun _ => rfl) off]
  exact Chain.embed_shift_mem_rangeLE j.pos hr (by cases b <;> simp [Boundary.starts]) _

theorem zDim (hr : 1 ≤ r) : L ≤ Module.finrank ℝ (zSpace b L r) := by
  classical
  have indep : LinearIndependent ℂ (@PauliWord.matrix L) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg w
    let coordinate : Ops L →ₗ[ℂ] ℂ :=
      { toFun := w.coeff, map_add' := w.coeff_add, map_smul' := w.coeff_smul }
    have eq := congrArg coordinate hg
    rw [map_sum, map_zero] at eq
    simpa [map_smul, coordinate] using eq
  have inj : Function.Injective (@singleZ L) := by
    intro i j h
    by_contra ne
    have eq := congrFun h i
    simp [singleZ, ne] at eq
  have lin : LinearIndependent ℝ (fun j : Fin L => (singleZ j).matrix) :=
    (indep.comp _ inj).restrict_scalars' _
  have sub : Submodule.span ℝ (Set.range fun j : Fin L => (singleZ j).matrix) ≤ zSpace b L r :=
    Submodule.span_le.mpr (by rintro _ ⟨j, rfl⟩; exact singleZ_mem j hr)
  simpa [finrank_span_eq_card lin] using Submodule.finrank_mono sub

end
end ReviewChecks
namespace ReviewChecks
open Physical
noncomputable section
variable {L r n : ℕ} {b : Boundary}

/-- Full qubit spaces with a prescribed energy. -/
def qubits (b : Boundary) (E : ∀ L, Ops L) : PhysicalChainFamily b where
  dim := 2
  sizes := {L | 0 < L}
  positive _ h := h
  labels _ _ := .full
  J L _ := (1 : Ops L)
  isometry L _ := (show (1 : Ops L).conjTranspose * (1 : Ops L) = (1 : Ops L) by simp)
  hamiltonian L _ := E L

def zPrefix (L r : ℕ) : PauliWord L := fun i => if i.val < r then .Z else .I

theorem zPrefix_mem (h : r ≤ L) (hL : 0 < L) :
    (zPrefix L r).matrix ∈ zSpace b L r := by
  apply Submodule.subset_span
  refine ⟨zPrefix L r, fun i => by unfold zPrefix; split <;> simp, ?_, rfl⟩
  let j : Fin L := ⟨0, hL⟩
  let e := Chain.shift j h
  have off (i : Fin L) (hi : i ∉ Set.range e) : zPrefix L r i = .I := by
    have hn : ¬ i.val < r := fun a => hi ⟨⟨i.val, a⟩,
      Fin.ext (by change (0 + i.val) % L = i.val; rw [zero_add, Nat.mod_eq_of_lt i.isLt])⟩
    simp [zPrefix, hn]
  rw [← PauliWord.embed_matrix e (zPrefix L r ∘ e) _ (fun _ => rfl) off]
  exact Chain.embed_shift_mem_rangeLE h le_rfl (by cases b <;> simp [Boundary.starts, j, h]) _

def bond (L : ℕ) : Ops L := if 2 ≤ L then (zPrefix L 2).matrix else 0
def fieldZ (L : ℕ) : Ops L := ∑ i : Fin L, (singleZ i).matrix
def parity (L : ℕ) : Ops L := (zPrefix L L).matrix

def prefactor (r : ℕ) := ((1/2 : ℝ) ^ r)⁻¹

theorem prefactor_pos (r : ℕ) : 0 < prefactor r := by unfold prefactor; positivity

theorem uniformLocal {H : PhysicalChainFamily b} {hL : L ∈ H.sizes} {A : H.Phys L hL}
    (mem : A ∈ H.localSpace L hL r) : Approximable H L hL (prefactor r) (1/2) A := by
  intro k
  rcases le_total r k with hk | hk
  · refine ⟨A, H.localSpace_mono L hL hk mem, ?_⟩
    rw [sub_self, show hsSquared (0 : H.Phys L hL) = 0 by simp [hsSquared, normalizedTrace]]
    exact mul_nonneg (mul_nonneg (prefactor_pos r).le (by positivity)) (hsSquared_nonneg _)
  · refine ⟨_, (H.localSpace L hL k).smul_mem (normalizedTrace A)
      (H.one_mem_localSpace L hL k), ?_⟩
    exact le_mul_of_one_le_left (hsSquared_nonneg (centered A))
      ((one_le_inv_mul₀ (by positivity : 0 < (1/2 : ℝ) ^ r)).mpr
        (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk))

theorem zWitness (E : ∀ L, Ops L) (hL : L ∈ (qubits b E).sizes) (hr : 1 ≤ r)
    (large : n + 2 ≤ L) (energy : E L ∈ zSpace b L r) :
    ∃ V, Witness (qubits b E) L hL n (prefactor r) (1/2) V := by
  refine ⟨zSpace b L r, fun _ h => zHermitian h, zIdentity, energy, ?_,
    fun _ h _ g => zCommute h g, ?_⟩
  · change n + Module.finrank ℝ (Submodule.span ℝ ({1, E L} : Set (Ops L))) ≤
      Module.finrank ℝ (zSpace b L r)
    have small : Module.finrank ℝ (Submodule.span ℝ ({1, E L} : Set (Ops L))) ≤ 2 := by
      apply (finrank_span_le_ncard _ ((Set.finite_singleton _).insert _)).trans
      simpa using Set.ncard_insert_le (1 : Ops L) {E L}
    exact (Nat.add_le_add_left small n).trans (large.trans (zDim hr))
  · intro A h
    apply uniformLocal
    exact ⟨A, zLocal h, Physical.compress_id (A : Ops L)⟩

end
end ReviewChecks
