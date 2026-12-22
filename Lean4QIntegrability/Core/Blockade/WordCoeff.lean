module

public import Lean4QIntegrability.Core.Blockade.Word
public import Mathlib.Algebra.BigOperators.Group.Finset.Powerset

/-! # Möbius inversion for compressed words

Erasing a common occupied site keeps both configurations legal. This allows
inclusion-exclusion on every subset of the common occupied sites without
extending the matrix to illegal configurations.
-/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {b : Boundary} {L : ℕ}

def clearBits (u : Bits L) (s : Finset (Fin L)) : Bits L :=
  fun i => if i ∈ s then 0 else u i

@[simp] theorem clearBits_apply (u : Bits L) (s : Finset (Fin L)) (i : Fin L) :
    clearBits u s i = if i ∈ s then 0 else u i := rfl

theorem Legal.clearBits {u : Bits L} (hu : Legal b u) (s : Finset (Fin L)) :
    Legal b (clearBits u s) :=
  hu.of_zero fun i e => by simp [e]

def eraseSites (x : Basis b L) (s : Finset (Fin L)) : Basis b L :=
  ⟨clearBits x.val s, x.property.clearBits s⟩

theorem eraseSites_val (x : Basis b L) (s : Finset (Fin L)) :
    (eraseSites x s).val = clearBits x.val s := rfl

@[simp] theorem eraseSites_apply (x : Basis b L) (s : Finset (Fin L)) (i : Fin L) :
    (eraseSites x s).val i = if i ∈ s then 0 else x.val i := rfl

@[simp] theorem eraseSites_empty (x : Basis b L) : eraseSites x ∅ = x := by
  apply Subtype.ext
  funext i
  simp

theorem eraseSites_insert (x : Basis b L) (s : Finset (Fin L)) (i : Fin L) :
    eraseSites (eraseSites x s) {i} = eraseSites x (insert i s) := by
  apply Subtype.ext
  funext j
  by_cases h : j = i <;> simp [h]

def commonSites (U V : Basis b L) : Finset (Fin L) :=
  occupiedSites U.val ∩ occupiedSites V.val

@[simp] theorem mem_commonSites {U V : Basis b L} {i : Fin L} :
    i ∈ commonSites U V ↔ U.val i = 1 ∧ V.val i = 1 := by simp [commonSites]

/-- Coefficient of the word with output U and input V, as a finite difference
of physical matrix entries. -/
def wordCoeff (U V : Basis b L) : Phys b L →ₗ[ℂ] ℂ where
  toFun A := ∑ s ∈ (commonSites U V).powerset,
    (-1 : ℂ) ^ s.card * A (eraseSites U s) (eraseSites V s)
  map_add' A B := by simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib]
  map_smul' c A := by
    simp only [Matrix.smul_apply, RingHom.id_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem wordCoeff_apply (U V : Basis b L) (A : Phys b L) :
    wordCoeff U V A = ∑ s ∈ (commonSites U V).powerset,
      (-1 : ℂ) ^ s.card * A (eraseSites U s) (eraseSites V s) := rfl

/-- Extend the coordinates by zero at illegal labels. -/
def atomCoeff (b : Boundary) (u v : Bits L) : Phys b L →ₗ[ℂ] ℂ :=
  if hu : Legal b u then
    if hv : Legal b v then wordCoeff ⟨u, hu⟩ ⟨v, hv⟩ else 0
  else 0

theorem atomCoeff_of_legal {u v : Bits L} (hu : Legal b u) (hv : Legal b v) :
    atomCoeff b u v = wordCoeff ⟨u, hu⟩ ⟨v, hv⟩ := by simp [atomCoeff, hu, hv]

theorem atomCoeff_eq_zero_of_not_legal_left {u : Bits L} (hu : ¬ Legal b u) (v : Bits L) :
    atomCoeff b u v = 0 := by simp [atomCoeff, hu]

theorem atomCoeff_eq_zero_of_not_legal_right (u : Bits L) {v : Bits L} (hv : ¬ Legal b v) :
    atomCoeff b u v = 0 := by simp [atomCoeff, hv]

/-- If an operator ignores site i, then no word using i contributes.
An off-diagonal bit at i forces zero entry. For a common occupied bit,
pair the subsets of common sites with and without i. -/
theorem wordCoeff_eq_zero_of_unused {U V : Basis b L} {i : Fin L}
    (hi : i ∈ wordSupport U V) {A : Phys b L}
    (unused : ∀ x y, A x y =
      if x.val i = y.val i then A (eraseSites x {i}) (eraseSites y {i}) else 0) :
    wordCoeff U V A = 0 := by
  rw [wordCoeff_apply]
  by_cases same : U.val i = V.val i
  · have both : i ∈ commonSites U V := by
      simp only [mem_commonSites, same, and_self]
      simpa only [mem_wordSupport, same, or_self] using hi
    rw [← Finset.insert_erase both, Finset.sum_powerset_insert (Finset.notMem_erase _ _),
      ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro s hs
    have no : i ∉ s := Finset.notMem_of_mem_powerset_of_notMem hs (Finset.notMem_erase _ _)
    have eq : (eraseSites U s).val i = (eraseSites V s).val i := by simp [same]
    have entry := unused (eraseSites U s) (eraseSites V s)
    rw [ite_eq_left eq, eraseSites_insert, eraseSites_insert] at entry
    rw [Finset.card_insert_of_notMem no, pow_succ, ← entry]
    simp
  · have notBoth : i ∉ commonSites U V :=
      fun h => same ((mem_commonSites.mp h).1.trans (mem_commonSites.mp h).2.symm)
    apply Finset.sum_eq_zero
    intro s hs
    have no := Finset.notMem_of_mem_powerset_of_notMem hs notBoth
    have ne : (eraseSites U s).val i ≠ (eraseSites V s).val i := by simpa [no] using same
    rw [unused (eraseSites U s) (eraseSites V s), ite_eq_right ne, mul_zero]

end
end Lean4QIntegrability.Blockade
