module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.TracelessBasis
public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Density
public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.EndpointTables

/-! A density modulo shorter windows is represented by its coefficient tables
with traceless letters at both ends. Every such table occurs independently. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges

open LocalCoordinates

abbrev Highest (d N : ℕ) := EndpointTables.Layer (Fin N) (Letter d) (StrictIndex d)

namespace Highest

variable {d n N : ℕ}

def labels (a : StrictIndex d) (middle : Fin n → Letter d) (b : StrictIndex d) :
    Fin (n + 2) → Letter d :=
  Fin.cons (.inr a) (Fin.snoc middle (.inr b) : Fin (n + 1) → Letter d)

@[simp] theorem labels_zero (a : StrictIndex d) (middle : Fin n → Letter d) (b : StrictIndex d) :
    labels a middle b 0 = .inr a := rfl

@[simp] theorem labels_last (a : StrictIndex d) (middle : Fin n → Letter d) (b : StrictIndex d) :
    labels a middle b (Fin.last (n + 1)) = .inr b := by
  change (Fin.snoc middle (.inr b) : Fin (n + 1) → Letter d) (Fin.last n) = _
  rw [Fin.snoc_last]

@[simp] theorem labels_middle (a : StrictIndex d) (middle : Fin n → Letter d) (b : StrictIndex d) :
    Fin.init (Fin.tail (labels a middle b)) = middle := by simp [labels]

theorem labels_eq {w : Fin (n + 2) → Letter d} {a b : StrictIndex d}
    (first : w 0 = .inr a) (last : w (Fin.last (n + 1)) = .inr b) :
    labels a (Fin.init (Fin.tail w)) b = w := by
  change Fin.cons (.inr a) (Fin.snoc (Fin.init (Fin.tail w)) (.inr b) : Fin (n + 1) → Letter d) = w
  rw [← first, ← last]
  change Fin.cons (w 0) (Fin.snoc (Fin.init (Fin.tail w)) (Fin.tail w (Fin.last n)) : Fin (n + 1) → Letter d) = w
  rw [Fin.snoc_init_self, Fin.cons_self_tail]

noncomputable def read (hd : 0 < d) : Density d N (n + 2) →ₗ[ℂ] Highest d N n where
  toFun A s m a b := coeff (siteBasis hd) (labels a m b) (A s)
  map_add' X Y := by funext s m a b; exact map_add (coeff (siteBasis hd) (labels a m b)) (X s) (Y s)
  map_smul' c X := by funext s m a b; exact map_smul (coeff (siteBasis hd) (labels a m b)) c (X s)

def fill (X : Highest d N n) (s : Fin N) (w : Fin (n + 2) → Letter d) : ℂ :=
  match w 0, w (Fin.last (n + 1)) with
  | .inr a, .inr b => X s (Fin.init (Fin.tail w)) a b
  | _, _ => 0

/-- Choose the density whose coefficients with an identity endpoint are zero. -/
noncomputable def realize (hd : 0 < d) (X : Highest d N n) : Density d N (n + 2) :=
  fun s => ∑ w, fill X s w • word (siteBasis hd) w

@[simp] theorem read_realize (hd : 0 < d) (X : Highest d N n) :
    read hd (realize hd X) = X := by
  classical
  funext s m a b
  change coeff (siteBasis hd) (labels a m b) (∑ w, fill X s w • word (siteBasis hd) w) = _
  simp [map_sum, map_smul, fill]

theorem assemble_lower (hd : 0 < d) (room : 2 * (n + 2) ≤ N) (A : Density d N (n + 2)) :
    assemble (by omega : n + 2 ≤ N) A ∈ Chain.rangeLE (Fin d) .periodic N (n + 1) ↔ read hd A = 0 := by
  rw [assemble_lower_iff (siteBasis hd) (siteBasis_unit hd) room A]
  constructor
  · intro h
    funext s m a b
    exact h s _ (by simp) (by simp)
  · intro h s w first last
    cases ha : w 0 with
    | inl a => exact (first ha).elim
    | inr a =>
      cases hb : w (Fin.last (n + 1)) with
      | inl b => exact (last hb).elim
      | inr b =>
        have eq := congrFun (congrFun (congrFun (congrFun h s) (Fin.init (Fin.tail w))) a) b
        change coeff (siteBasis hd) (labels a _ b) (A s) = 0 at eq
        rwa [labels_eq ha hb] at eq

end Highest
end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges
