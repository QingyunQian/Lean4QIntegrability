module

public import Lean4QIntegrability.Core.Lattice.Locality
public import Mathlib.LinearAlgebra.Basis.Defs
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Product-basis coordinates of a finite ring for any on-site dimension.
Choosing the identity as one of the basis vectors makes locality an exact
vanishing condition on the coordinates outside the allowed windows. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open Module

namespace LocalCoordinates

variable {α : Type*} [Fintype α] {d N : ℕ}
variable (b : Basis α ℂ (Matrix (Fin d) (Fin d) ℂ))

/-- The basis word obtained by choosing one basis matrix at each site. -/
noncomputable def word (v : Fin N → α) : Op (Fin d) (Fin N) := Op.tensor fun i => b (v i)

/-- Extract a product-basis coefficient by applying the on-site dual basis
to the matrix units at each product-basis entry. -/
noncomputable def coeff (v : Fin N → α) : Op (Fin d) (Fin N) →ₗ[ℂ] ℂ where
  toFun Q := ∑ s, ∑ t, Q s t * ∏ i, b.repr (Matrix.single (s i) (t i) 1) (v i)
  map_add' X Y := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c X := by simp [mul_assoc, ← Finset.mul_sum]

omit [Fintype α] in
private theorem single_site_coeff (v : α) (A : Matrix (Fin d) (Fin d) ℂ) :
    ∑ i, ∑ j, A i j * b.repr (Matrix.single i j 1) v = b.repr A v := by
  let c := b.coord v
  have single (i j : Fin d) : Matrix.single i j (A i j) = A i j • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have eq := congrArg c (Matrix.sum_sum_single A)
  have mat : Matrix.of A = A := by ext; rfl
  rw [mat] at eq
  simpa only [map_sum, single, map_smul, RingHom.id_apply, smul_eq_mul, c,
    Basis.coord_apply] using eq

omit [Fintype α] in
theorem coeff_tensor (v : Fin N → α) (A : Fin N → Matrix (Fin d) (Fin d) ℂ) :
    coeff b v (Op.tensor A) = ∏ i, b.repr (A i) (v i) := by
  let f (i : Fin N) (s t : Fin d) := A i s t * b.repr (Matrix.single s t 1) (v i)
  change (∑ s : Fin N → Fin d, ∑ t : Fin N → Fin d, (∏ i, A i (s i) (t i)) * ∏ i, b.repr (Matrix.single (s i) (t i) 1) (v i)) = _
  simp only [← Finset.prod_mul_distrib]
  change (∑ s : Fin N → Fin d, ∑ t : Fin N → Fin d, ∏ i, f i (s i) (t i)) = _
  have inner (s : Fin N → Fin d) := (Fintype.prod_sum (fun i (t : Fin d) => f i (s i) t)).symm
  simp_rw [inner]
  rw [← Fintype.prod_sum (fun (i : Fin N) (s : Fin d) => ∑ t, f i s t)]
  exact Finset.prod_congr rfl fun i _ => single_site_coeff b _ _

omit [Fintype α] in
@[simp] theorem coeff_word [DecidableEq α] (v w : Fin N → α) :
    coeff b v (word b w) = if w = v then 1 else 0 := by
  rw [word, coeff_tensor]
  simp only [Basis.repr_self_apply, Fintype.prod_boole, funext_iff]
  split_ifs <;> rfl

omit [Fintype α] in
theorem span_words (n : ℕ) : Submodule.span ℂ (Set.range (word (N := n) b)) = ⊤ := by
  classical
  have : Finite α := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite α
  have ind : LinearIndependent ℂ (word (N := n) b) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg w
    have eq := congrArg (coeff b w) hg
    simpa [map_sum, map_smul] using eq
  apply ind.span_eq_top_of_card_eq_finrank'
  rw [Fintype.card_fun, ← Module.finrank_eq_card_basis b, Module.finrank_matrix,
    Module.finrank_matrix]
  simp [mul_pow]

theorem reconstruct (Q : Op (Fin d) (Fin N)) :
    ∑ w : Fin N → α, (coeff b w Q) • word b w = Q := by
  classical
  have mem : Q ∈ Submodule.span ℂ (Set.range (word (N := N) b)) := by rw [span_words]; trivial
  induction mem using Submodule.span_induction with
  | mem Q hw => obtain ⟨w, rfl⟩ := hw; simp [ite_smul]
  | zero => simp
  | add X Y _ _ hx hy => simp [add_smul, Finset.sum_add_distrib, hx, hy]
  | smul a X _ hx => simp [mul_smul, ← Finset.smul_sum, hx]

/-- Record the identity word separately so the empty periodic lattice is included. -/
def Within (unit : α) (w : Fin N → α) (k : ℕ) : Prop :=
  (∀ i, w i = unit) ∨ ∃ start : Fin N, ∀ i, w i ≠ unit → ∃ p < k, i = Chain.offset start p

omit [Fintype α] in
private theorem unit_word {unit : α} (hu : b unit = 1) :
    word (N := N) b (fun _ => unit) = 1 := by
  ext s t
  change (∏ i, b unit (s i) (t i)) = _
  simp [hu, Matrix.one_apply, Fintype.prod_boole, funext_iff]

omit [Fintype α] in
theorem embed_word {m : ℕ} (e : Fin m ↪ Fin N) {unit : α} (hu : b unit = 1)
    (v : Fin m → α) (w : Fin N → α) (on : ∀ i, w (e i) = v i)
    (off : ∀ i ∉ Set.range e, w i = unit) : Op.embed e (word b v) = word b w := by
  classical
  ext s t
  simp only [Op.embed_apply, word, Op.tensor_apply, Function.comp_apply]
  split_ifs with agrees
  · apply Fintype.prod_of_injective e e.injective
    · intro i hi
      have same := agrees i (fun j eq => hi ⟨j, eq⟩)
      rw [off i hi, hu, same]
      exact Matrix.one_apply_eq _
    · intro j
      rw [on]
  · push Not at agrees
    obtain ⟨i, outside, different⟩ := agrees
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [off i (fun ⟨j, eq⟩ => outside j eq), hu]
    simp [different]

omit [Fintype α] in
theorem word_mem_range {unit : α} (hu : b unit = 1) {w : Fin N → α} {k : ℕ}
    (hw : Within unit w k) : word b w ∈ Chain.rangeLE (Fin d) .periodic N k := by
  rcases hw with allId | ⟨j, hj⟩
  · rw [show w = fun _ => unit from funext allId, unit_word b hu]
    exact Chain.one_mem_rangeLE
  · let e := Chain.shift j (min_le_right k N)
    have off (i : Fin N) (hi : i ∉ Set.range e) : w i = unit := by
      by_contra active
      obtain ⟨p, pk, rfl⟩ := hj i active
      have fits : p % N < min k N := lt_min (lt_of_le_of_lt (Nat.mod_le _ _) pk) (Nat.mod_lt _ j.pos)
      apply hi
      refine ⟨⟨p % N, fits⟩, Fin.ext ?_⟩
      simp [e, Nat.add_mod]
    rw [← embed_word b e hu (w ∘ e) w (fun _ => rfl) off]
    exact Chain.embed_shift_mem_rangeLE (min_le_right k N) (min_le_left k N)
      (Finset.mem_univ j) _

omit [Fintype α] in
/-- At every chain length, a native periodic operator is k-local exactly when
all words whose supports fit in no k-site interval have zero coefficient. -/
theorem mem_range_iff {unit : α} (hu : b unit = 1) (Q : Op (Fin d) (Fin N)) (k : ℕ) :
    Q ∈ Chain.rangeLE (Fin d) .periodic N k ↔
      ∀ w : Fin N → α, ¬ Within unit w k → coeff b w Q = 0 := by
  classical
  have : Finite α := Module.Finite.finite_basis b
  let _ := Fintype.ofFinite α
  constructor
  · intro mem w hw
    induction mem using Submodule.span_induction with
    | mem Q gen =>
      rcases gen with idQ | ⟨m, hm, short, j, _, A, rfl⟩
      · obtain rfl : Q = 1 := idQ
        rw [← unit_word (N := N) b hu, coeff_word, ite_eq_right]
        rintro rfl
        exact hw (Or.inl fun _ => rfl)
      · let e := Chain.shift j hm
        rw [← reconstruct b A, Op.embed_sum]
        simp only [map_sum, Op.embed_smul, map_smul]
        apply Finset.sum_eq_zero
        intro v _
        let x := Function.extend e v (fun _ => unit)
        have on (a : Fin m) : x (e a) = v a := e.injective.extend_apply _ _ a
        have off (i : Fin N) (hi : i ∉ Set.range e) : x i = unit := Function.extend_apply' _ _ _ hi
        have fit : Within unit x k := by
          refine Or.inr ⟨j, fun i h => ?_⟩
          obtain ⟨a, rfl⟩ : i ∈ Set.range e := by by_contra miss; exact h (off i miss)
          exact ⟨a.val, a.isLt.trans_le short, rfl⟩
        have ne : x ≠ w := fun eq => hw (eq ▸ fit)
        rw [embed_word b e hu v x on off, coeff_word, ite_eq_right ne, smul_zero]
    | zero => exact map_zero _
    | add X Y _ _ hx hy => rw [map_add, hx, hy, add_zero]
    | smul a X _ hx => rw [map_smul, hx, smul_zero]
  · intro vanishes
    rw [← reconstruct b Q]
    apply Submodule.sum_mem
    intro w _
    by_cases hw : Within unit w k
    · exact Submodule.smul_mem _ _ (word_mem_range b hu hw)
    · rw [vanishes w hw, zero_smul]
      exact Submodule.zero_mem _


end LocalCoordinates
end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
