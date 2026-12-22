module

public import Lean4QIntegrability.Core.Blockade.Locality

/-! # Canonical words on the blockade basis

At each site the pair (0,0) means the identity. Every other pair (u,v)
requires the output bit u and the input bit v at this site. -/

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {b : Boundary} {L : ℕ}

def SiteMatch (u v x y : Fin 2) : Prop :=
  (u = 0 ∧ v = 0 ∧ x = y) ∨ (u = x ∧ v = y)

instance (u v x y : Fin 2) : Decidable (SiteMatch u v x y) := by
  unfold SiteMatch
  infer_instance

/-- The identity, number operator, raising operator or lowering operator. -/
def wordLetter (u v : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun x y => if SiteMatch u v x y then 1 else 0

@[simp] theorem wordLetter_zero : wordLetter 0 0 = 1 := by
  ext x y
  simp only [wordLetter, Matrix.of_apply, Matrix.one_apply]
  congr 1
  exact propext ⟨fun h => h.elim (fun a => a.2.2) (fun a => a.1.symm.trans a.2),
    fun e => Or.inl ⟨rfl, rfl, e⟩⟩

/-- Allow arbitrary bit strings before compression. This version also handles
terms that become zero because one of the two strings is illegal. -/
def atom (b : Boundary) (u v : Bits L) : Phys b L :=
  compress b L (Op.tensor fun i => wordLetter (u i) (v i))

/-- Both labels are legal, so the matrix has a unit entry at this pair. -/
abbrev word (U V : Basis b L) : Phys b L := atom b U.val V.val

theorem atom_apply (u v : Bits L) (x y : Basis b L) :
    atom b u v x y = if ∀ i, SiteMatch (u i) (v i) (x.val i) (y.val i) then 1 else 0 := by
  simp only [atom, compress_apply, Op.tensor_apply, wordLetter, Matrix.of_apply]
  by_cases h : ∀ i, SiteMatch (u i) (v i) (x.val i) (y.val i)
  · simp [h]
  · rw [ite_eq_right h]
    obtain ⟨i, hi⟩ := not_forall.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)

theorem word_apply (U V x y : Basis b L) :
    word U V x y =
      if ∀ i, SiteMatch (U.val i) (V.val i) (x.val i) (y.val i) then 1 else 0 :=
  atom_apply U.val V.val x y

@[simp] theorem word_apply_self (U V : Basis b L) : word U V U V = 1 := by
  rw [word_apply]
  exact ite_eq_left (fun _ => Or.inr ⟨rfl, rfl⟩)

theorem SiteMatch.swap {u v x y : Fin 2} (h : SiteMatch u v x y) : SiteMatch v u y x :=
  h.imp (fun a => ⟨a.2.1, a.1, a.2.2.symm⟩) And.symm

theorem atom_transpose (b : Boundary) (u v : Bits L) :
    (atom b u v).transpose = atom b v u := by
  ext x y
  rw [Matrix.transpose_apply, atom_apply, atom_apply]
  congr 1
  exact propext ⟨fun h i => (h i).swap, fun h i => (h i).swap⟩

theorem Legal.of_zero {x u : Bits L} (hx : Legal b x) (h : ∀ i, x i = 0 → u i = 0) :
    Legal b u := by
  intro i hi
  exact (hx i hi).imp (h i) (h _)

theorem atom_eq_zero_of_not_legal_left {u : Bits L} (hu : ¬ Legal b u) (v : Bits L) :
    atom b u v = 0 := by
  ext x y
  rw [atom_apply, Matrix.zero_apply, ite_eq_right]
  exact fun h => hu (x.property.of_zero fun i e =>
    (h i).elim (fun a => a.1) (fun a => a.1.trans e))

theorem atom_eq_zero_of_not_legal_right (u : Bits L) {v : Bits L} (hv : ¬ Legal b v) :
    atom b u v = 0 := by
  ext x y
  rw [atom_apply, Matrix.zero_apply, ite_eq_right]
  exact fun h => hv (y.property.of_zero fun i e =>
    (h i).elim (fun a => a.2.1) (fun a => a.2.trans e))

def occupiedSites (u : Bits L) : Finset (Fin L) := Finset.univ.filter fun i => u i = 1

@[simp] theorem mem_occupiedSites {u : Bits L} {i : Fin L} :
    i ∈ occupiedSites u ↔ u i = 1 := by simp [occupiedSites]

def wordSupport (U V : Basis b L) : Finset (Fin L) :=
  occupiedSites U.val ∪ occupiedSites V.val

@[simp] theorem mem_wordSupport {U V : Basis b L} {i : Fin L} :
    i ∈ wordSupport U V ↔ U.val i = 1 ∨ V.val i = 1 := by simp [wordSupport]

/-- The empty support is covered even on the empty chain. Otherwise the
interval starts at an allowed site and uses at most k distinct sites. -/
def Covered (b : Boundary) (k : ℕ) (S : Finset (Fin L)) : Prop :=
  S = ∅ ∨ ∃ m, ∃ h : m ≤ L, m ≤ k ∧ ∃ j ∈ b.starts L m,
    ∀ i ∈ S, ∃ a, Chain.shift j h a = i

end
end Lean4QIntegrability.Blockade
