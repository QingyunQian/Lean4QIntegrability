module

public import Lean4QIntegrability.Knowledge.Pauli.PauliAlgebra
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions

@[expose] public section

namespace Lean4QIntegrability

/-- Every nonidentity factor lies in one cyclic interval of length k.
The identity word also exists on the empty chain. -/
def PauliWord.Within {N} (w : PauliWord N) (k : ℕ) : Prop :=
  (∀ i, w i = .I) ∨ ∃ start : Fin N,
    ∀ i, w i ≠ .I → ∃ d < k, i = Chain.offset start d

theorem PauliWord.Within.mono {N k l} {w : PauliWord N} (h : w.Within k)
    (hle : k ≤ l) : w.Within l := by
  rcases h with hi | ⟨j, hj⟩
  · exact Or.inl hi
  · refine Or.inr ⟨j, fun i h => ?_⟩
    obtain ⟨d, hd, rfl⟩ := hj i h
    exact ⟨d, Nat.lt_of_lt_of_le hd hle, rfl⟩

namespace PauliWord

@[simp] theorem identity_matrix (N : ℕ) :
    matrix (fun _ : Fin N => Pauli.I) = (1 : Op (Fin 2) (Fin N)) := by
  ext s t
  change (∏ i, (1 : Matrix (Fin 2) (Fin 2) ℂ) (s i) (t i)) = _
  simp [Matrix.one_apply, Fintype.prod_boole, funext_iff]

/-- Every block matrix is a linear combination of Pauli strings on that block. -/
theorem span_all (m : ℕ) : Submodule.span ℂ (Set.range (@matrix m)) = ⊤ := by
  classical
  have independent : LinearIndependent ℂ (@matrix m) := by
    apply Fintype.linearIndependent_iff.mpr
    intro g hg w
    let coordinate : Op (Fin 2) (Fin m) →ₗ[ℂ] ℂ :=
      { toFun := w.coeff, map_add' := coeff_add w, map_smul' := coeff_smul w }
    have eq := congrArg coordinate hg
    rw [map_sum, map_zero] at eq
    simpa [map_smul, coordinate] using eq
  apply independent.span_eq_top_of_card_eq_finrank'
  change Fintype.card (Fin m → Pauli) = Module.finrank ℂ (Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ)
  rw [Module.finrank_matrix]
  simp [show Fintype.card Pauli = 4 by decide, ← mul_pow]

/-- Embedding a string extends its labels by identities at all unused sites. -/
theorem embed_matrix {m N} (e : Fin m ↪ Fin N) (v : PauliWord m) (w : PauliWord N)
    (inside : ∀ a, w (e a) = v a) (outside : ∀ i ∉ Set.range e, w i = .I) :
    Op.embed e v.matrix = w.matrix := by
  classical
  ext s t
  simp only [Op.embed_apply, matrix, PauliString.toOp, Op.tensor_apply, Function.comp_apply]
  split_ifs with agrees
  · apply Fintype.prod_of_injective e e.injective
    · intro i hi
      have same := agrees i (fun a h => hi ⟨a, h⟩)
      rw [outside i hi, same]
      exact Matrix.one_apply_eq _
    · intro a
      rw [inside]
  · push Not at agrees
    obtain ⟨i, off, different⟩ := agrees
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [outside i (fun ⟨a, h⟩ => off a h)]
    simp [Pauli.matrix, different]

theorem mem_rangeLE {N k} {w : PauliWord N} (hw : w.Within k) :
    w.matrix ∈ Chain.rangeLE (Fin 2) .periodic N k := by
  rcases hw with allId | ⟨j, hj⟩
  · rw [show w = fun _ => .I from funext allId, identity_matrix]
    exact Chain.one_mem_rangeLE
  · let m := min k N
    let e := Chain.shift j (min_le_right k N)
    have off (i : Fin N) (hi : i ∉ Set.range e) : w i = .I := by
      by_contra active
      obtain ⟨d, dk, rfl⟩ := hj i active
      have fits : d % N < m := lt_min (lt_of_le_of_lt (Nat.mod_le _ _) dk) (Nat.mod_lt _ j.pos)
      apply hi
      refine ⟨⟨d % N, fits⟩, ?_⟩
      apply Fin.ext
      simp [e, Nat.add_mod]
    rw [← embed_matrix e (w ∘ e) w (fun _ => rfl) off]
    exact Chain.embed_shift_mem_rangeLE (min_le_right k N) (min_le_left k N)
      (by simp [Boundary.starts]) _

/-- The native periodic range space is exactly the span used in Pauli coefficient elimination. -/
theorem rangeLE_eq_span (N k : ℕ) :
    Chain.rangeLE (Fin 2) .periodic N k =
      Submodule.span ℂ {A | ∃ w : PauliWord N, w.Within k ∧ w.matrix = A} := by
  classical
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro Q (rfl | ⟨m, hm, hk, j, _, A, rfl⟩)
    · apply Submodule.subset_span
      exact ⟨fun _ => .I, Or.inl (fun _ => rfl), identity_matrix N⟩
    · let e := Chain.shift j hm
      have mem : A ∈ Submodule.span ℂ (Set.range (@matrix m)) := by rw [span_all]; trivial
      change Op.embed e A ∈ _
      induction mem using Submodule.span_induction with
      | mem A h =>
        obtain ⟨v, rfl⟩ := h
        let w : PauliWord N := Function.extend e v (fun _ => .I)
        have on (a : Fin m) : w (e a) = v a := e.injective.extend_apply _ _ a
        have off (i : Fin N) (hi : i ∉ Set.range e) : w i = .I := Function.extend_apply' _ _ _ hi
        apply Submodule.subset_span
        refine ⟨w, Or.inr ⟨j, ?_⟩, (embed_matrix e v w on off).symm⟩
        intro i active
        obtain ⟨a, rfl⟩ : i ∈ Set.range e := by by_contra h; exact active (off i h)
        exact ⟨a.val, a.isLt.trans_le hk, rfl⟩
      | zero => simp
      | add A B _ _ ha hb => exact Op.embed_add e A B ▸ Submodule.add_mem _ ha hb
      | smul a A _ ha => exact Op.embed_smul e a A ▸ Submodule.smul_mem _ a ha
  · apply Submodule.span_le.mpr
    rintro _ ⟨w, hw, rfl⟩
    exact mem_rangeLE hw

/-- Every position that a boundary allows is a position on the ring, so each range space
lies in the periodic one. -/
private theorem rangeLE_le_periodic (b : Boundary) (N k : ℕ) :
    Chain.rangeLE (Fin 2) b N k ≤ Chain.rangeLE (Fin 2) .periodic N k := by
  apply Submodule.span_mono
  rintro Q (hQ | ⟨m, h, hk, j, -, A, rfl⟩)
  · exact Or.inl hQ
  · exact Or.inr ⟨m, h, hk, j, Finset.mem_univ j, A, rfl⟩

theorem coeff_eq_zero_of_not_within {b : Boundary} {N k} {Q : Op (Fin 2) (Fin N)}
    (hQ : Q ∈ Chain.rangeLE (Fin 2) b N k)
    (w : PauliWord N) (hw : ¬ w.Within k) : w.coeff Q = 0 := by
  replace hQ := rangeLE_le_periodic b N k hQ
  rw [rangeLE_eq_span] at hQ
  induction hQ using Submodule.span_induction with
  | mem A h =>
    obtain ⟨v, hv, rfl⟩ := h
    have hne : w ≠ v := fun e => hw (e ▸ hv)
    simp [hne]
  | zero => simp
  | add _ _ _ _ ha hb => simp [ha, hb]
  | smul a _ _ ha => simp [ha]

theorem reconstruct {b : Boundary} {N k} {Q : Op (Fin 2) (Fin N)}
    (hQ : Q ∈ Chain.rangeLE (Fin 2) b N k) :
    (∑ w : PauliWord N, w.coeff Q • w.matrix) = Q := by
  classical
  replace hQ := rangeLE_le_periodic b N k hQ
  rw [rangeLE_eq_span] at hQ
  induction hQ using Submodule.span_induction with
  | mem A h =>
    obtain ⟨v, _, rfl⟩ := h
    simp [ite_smul]
  | zero => simp
  | add _ _ _ _ ha hb => simp [add_smul, Finset.sum_add_distrib, ha, hb]
  | smul a _ _ ha => simp [mul_smul, ← Finset.smul_sum, ha]

end PauliWord
end Lean4QIntegrability
