import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Basic
import Lean4QIntegrability.Knowledge.Pauli.Locality

open Lean4QIntegrability Lean4QIntegrability.NoHigherLocalCharges

namespace ReviewChecks

private def zeroChain (b : Boundary) : ChainFamily b where
  dim := 2
  sizes := {N | 0 < N}
  positive _ h := h
  hamiltonian _ _ := 0

private theorem zeroRange (b : Boundary) : IsInteractionRange (zeroChain b) 0 :=
  ⟨⟨0, fun _ _ _ => Submodule.zero_mem _⟩, fun _ _ => Nat.zero_le _⟩

/-- Z on the first m sites and the identity elsewhere. -/
private def prefixZ (m N : ℕ) : PauliWord N := fun i => if i.val < m then .Z else .I

private theorem prefixRange (b : Boundary) {N m : ℕ} (hN : 0 < N) (hm : m ≤ N) :
    IsLeast {k | (prefixZ m N).matrix ∈ Chain.rangeLE (Fin 2) b N k} m := by
  classical
  let j : Fin N := ⟨0, hN⟩
  let e := Chain.shift j hm
  have pos (i : Fin m) : (e i).val = i.val := by
    simp [e, j, Chain.shift, Chain.offset, Nat.mod_eq_of_lt (i.isLt.trans_le hm)]
  have start : j ∈ b.starts N m := by cases b <;> simp [Boundary.starts, j, hm]
  constructor
  · have off (i : Fin N) (hi : i ∉ Set.range e) : prefixZ m N i = .I := by
      have outside : ¬ i.val < m := fun h => hi ⟨⟨i.val, h⟩, Fin.ext (pos _)⟩
      simp [prefixZ, outside]
    rw [← PauliWord.embed_matrix e ((prefixZ m N) ∘ e) _ (fun _ => rfl) off]
    exact Chain.embed_shift_mem_rangeLE hm le_rfl start _
  · intro k mem
    by_contra! h
    have active (i : Fin m) : prefixZ m N (e i) ≠ .I := by simp [prefixZ, pos]
    have notWithin : ¬ (prefixZ m N).Within k := by
      rintro (trivialWord | ⟨j', covers⟩)
      · let i : Fin m := ⟨0, by omega⟩
        exact active i (trivialWord _)
      · have cover (i : Fin m) : ∃ a : Fin k, e i = Chain.offset j' a.val := by
          obtain ⟨a, ha, eq⟩ := covers _ (active i)
          exact ⟨⟨a, ha⟩, eq⟩
        choose f hf using cover
        have injective : Function.Injective f := fun i l eq => e.injective (by rw [hf i, eq, ← hf l])
        have := Fintype.card_le_of_injective f injective
        exact h.not_ge (by simpa using this)
    have := PauliWord.coeff_eq_zero_of_not_within mem (prefixZ m N) notWithin
    simp at this

private def shortSizes (b : Boundary) (N : ℕ) : Prop :=
  N = 2 ∨ (b = .periodic ∧ N = 1)

private def shortZero (b : Boundary) : ChainFamily b where
  dim := 2
  sizes := {N | shortSizes b N}
  positive N hn := by rcases hn with h | ⟨_, h⟩ <;> omega
  hamiltonian _ _ := 0

private theorem shortRange (b : Boundary) : IsInteractionRange (shortZero b) 0 :=
  ⟨⟨0, fun _ _ _ => Submodule.zero_mem _⟩, fun _ _ => Nat.zero_le _⟩

private def scalarChain (b : Boundary) : ChainFamily b where
  dim := 1
  sizes := {N | 0 < N}
  positive _ h := h
  hamiltonian _ _ := 0

private theorem scalarRange (b : Boundary) : IsInteractionRange (scalarChain b) 0 :=
  ⟨⟨0, fun _ _ _ => Submodule.zero_mem _⟩, fun _ _ => Nat.zero_le _⟩

/-- On a one-dimensional product space every matrix is a scalar times the identity. -/
private theorem scalarMember {b : Boundary} {N : ℕ} (Q : Op (Fin 1) (Fin N)) :
    Q ∈ Chain.rangeLE (Fin 1) b N 0 := by
  let s : Fin N → Fin 1 := fun _ => 0
  have eq : Q = Q s s • 1 := by
    ext x y
    rw [Subsingleton.elim x s, Subsingleton.elim y s]
    simp
  rw [eq]
  exact Submodule.smul_mem _ _ Chain.one_mem_rangeLE

private def reductionAt {b} (H : ChainFamily b) (r k N : ℕ) : Prop :=
  ∀ (hn : N ∈ H.sizes) Q, Chain.IsLocalCharge b k (H.hamiltonian N hn) Q →
    Q ∈ Chain.rangeLE (Fin H.dim) b N r

end ReviewChecks
