module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.Algebra.Module.Submodule.Map
public import Mathlib.Order.Bounds.Basic

@[expose] public section

namespace Lean4QIntegrability

/-- Local operators at one size. The space at each range contains all the shorter ranges. -/
structure Locality (E : Type*) [AddCommMonoid E] [Module ℂ E] where
  space : ℕ → Submodule ℂ E
  mono : Monotone space

namespace Locality

variable {E E' : Type*} [AddCommMonoid E] [Module ℂ E] [AddCommMonoid E'] [Module ℂ E']
  (F : Locality E)

/-- Apply the same linear map at every range, for instance compression to a physical space. -/
noncomputable def map (f : E →ₗ[ℂ] E') : Locality E' where
  space k := (F.space k).map f
  mono _ _ h := Submodule.map_mono (F.mono h)

theorem mem_mono (Q : E) : Monotone fun k => Q ∈ F.space k :=
  fun _ _ h hQ => F.mono h hQ

/-- Exact ranges of the hierarchy start at one. Level zero is still available as a bound. -/
def ExactRange (Q : E) (k : ℕ) : Prop :=
  1 ≤ k ∧ Q ∈ F.space k ∧ Q ∉ F.space (k - 1)

variable {F} {Q : E} {k l : ℕ}

theorem exactRange_iff_isLeast :
    F.ExactRange Q k ↔ 1 ≤ k ∧ IsLeast {r | Q ∈ F.space r} k := by
  constructor
  · rintro ⟨hk, hQ, hprev⟩
    exact ⟨hk, hQ, fun _ hr => le_of_not_gt fun lt =>
      hprev (F.mono (Nat.le_sub_one_of_lt lt) hr)⟩
  · rintro ⟨hk, hQ, hleast⟩
    exact ⟨hk, hQ, fun hprev => (Nat.sub_one_lt (Nat.ne_of_gt hk)).not_ge (hleast hprev)⟩

theorem ExactRange.mem_iff (h : F.ExactRange Q k) :
    Q ∈ F.space l ↔ k ≤ l :=
  ⟨fun hl => (exactRange_iff_isLeast.mp h).2.2 hl, fun hkl => F.mono hkl h.2.1⟩

theorem ExactRange.unique (hk : F.ExactRange Q k) (hl : F.ExactRange Q l) : k = l :=
  le_antisymm (hk.mem_iff.mp hl.2.1) (hl.mem_iff.mp hk.2.1)

end Locality
end Lean4QIntegrability
