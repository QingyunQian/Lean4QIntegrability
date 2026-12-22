module

public import Lean4QIntegrability.Core.Locality.Basic
public import Mathlib.Algebra.Algebra.Basic
public import Mathlib.Algebra.Module.Submodule.Ker

@[expose] public section

namespace Lean4QIntegrability.Locality

variable {E : Type*} [Ring E] [Algebra ℂ E] {F : Locality E} {H Q : E} {r k : ℕ}

/-- The conserved operators at each range form a locality. Intersect each level with
the kernel of the commutator with the Hamiltonian. -/
noncomputable def charges (F : Locality E) (H : E) : Locality E where
  space k := F.space k ⊓ (LinearMap.mulLeft ℂ H - LinearMap.mulRight ℂ H).ker
  mono _ _ h := inf_le_inf_right _ (F.mono h)

@[simp] theorem mem_charges :
    Q ∈ (F.charges H).space k ↔ Q ∈ F.space k ∧ Commute H Q := by
  simp [charges, Submodule.mem_inf, LinearMap.mem_ker, sub_eq_zero, commute_iff_eq]

/-- An operator enters the charge spaces at its ordinary or compressed range,
provided it commutes with the Hamiltonian. -/
theorem exactRange_charges_iff :
    (F.charges H).ExactRange Q k ↔ F.ExactRange Q k ∧ Commute H Q := by
  simp only [ExactRange, mem_charges]
  constructor
  · rintro ⟨hk, ⟨hQ, hcomm⟩, hprev⟩
    exact ⟨⟨hk, hQ, fun h => hprev ⟨h, hcomm⟩⟩, hcomm⟩
  · rintro ⟨⟨hk, hQ, hprev⟩, hcomm⟩
    exact ⟨hk, ⟨hQ, hcomm⟩, fun h => hprev h.1⟩

/-- Strict growth detects an exact-range charge. No self-adjointness is required. -/
theorem charges_lt_iff :
    (F.charges H).space (k - 1) < (F.charges H).space k ↔
      ∃ Q, F.ExactRange Q k ∧ Commute H Q := by
  simp_rw [← exactRange_charges_iff]
  constructor
  · intro h
    obtain ⟨Q, hQ, hprev⟩ := IsConcreteLE.exists_of_lt h
    have hk : k ≠ 0 := by
      rintro rfl
      exact hprev hQ
    exact ⟨Q, Nat.pos_of_ne_zero hk, hQ, hprev⟩
  · rintro ⟨Q, _, hQ, hprev⟩
    exact lt_of_le_not_ge ((F.charges H).mono (Nat.sub_le _ _)) (fun h => hprev (h hQ))

/-- Stability at a smaller range says every charge at the larger range already belongs
to that smaller local space. -/
theorem charges_eq_iff (hrk : r ≤ k) :
    (F.charges H).space k = (F.charges H).space r ↔
      ∀ Q ∈ F.space k, Commute H Q → Q ∈ F.space r := by
  constructor
  · intro heq Q hQ hcomm
    have hk : Q ∈ (F.charges H).space k := mem_charges.mpr ⟨hQ, hcomm⟩
    rw [heq] at hk
    exact (mem_charges.mp hk).1
  · intro h
    refine le_antisymm ?_ ((F.charges H).mono hrk)
    intro Q hQ
    obtain ⟨hk, hcomm⟩ := mem_charges.mp hQ
    exact mem_charges.mpr ⟨h Q hk hcomm, hcomm⟩

end Lean4QIntegrability.Locality
