module

public import Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Slices
import Mathlib.Tactic.Module

/-!
# Passing the finite rigidity test to arbitrary bond corrections

The test is closed under scalar parts, addition and complex rescaling.
A pair of consecutive corrections is fixed modulo one-site terms by
the same scalar in both positions.
-/

@[expose] public section

namespace Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial

attribute [local instance] LieRing.ofAssociativeRing

noncomputable section

def Probe (h A : Bond) (G U : Site) : Prop :=
  ∀ Q V, (∀ i j, Link (cut h i j) (cut A i j) Q V) → Link G U Q V

def Access (h : Bond) (G : Site) : Prop := ∀ A, ∃ U, Probe h A G U

structure Spanning (h : Bond) (G : Frame) : Prop where
  rigid : Rigid G
  read : ∀ i, Access h (G i)

theorem cut_access (h : Bond) (i j : Fin 3) : Access h (cut h i j) :=
  fun A => ⟨cut A i j, fun _ _ f => f i j⟩

theorem scalar_access (h : Bond) {G : Site} (hs : Scalar G) : Access h G := by
  intro A
  refine ⟨0, fun Q V _ => ?_⟩
  rw [Link, zero_lie, hs.lie]

theorem Access.add {h : Bond} {G T : Site} (hg : Access h G) (ht : Access h T) :
    Access h (G + T) := by
  intro A
  obtain ⟨U,hu⟩ := hg A
  obtain ⟨W,hw⟩ := ht A
  refine ⟨U + W, fun Q V f => ?_⟩
  unfold Link
  rw [add_lie, add_lie, show ⁅U,Q⁆ = ⁅G,V⁆ from hu Q V f, show ⁅W,Q⁆ = ⁅T,V⁆ from hw Q V f]

theorem Access.smul {h : Bond} {G : Site} (hg : Access h G) (c : ℂ) :
    Access h (c • G) := by
  intro A
  obtain ⟨U,hu⟩ := hg A
  refine ⟨c • U, fun Q V f => ?_⟩
  unfold Link
  rw [smul_lie, smul_lie, show ⁅U,Q⁆ = ⁅G,V⁆ from hu Q V f]

theorem Access.sub {h : Bond} {G T : Site} (hg : Access h G) (ht : Access h T) :
    Access h (G - T) := by
  simpa [sub_eq_add_neg] using hg.add (ht.smul (-1))

theorem Access.normalize {h : Bond} {M : Site} (hg : Access h M) {c : ℂ} (hc : c ≠ 0)
    {P : Site} (eq : M = c • P) : Access h P := by
  rw [eq] at hg
  simpa only [inv_smul_smul₀ hc] using hg.smul c⁻¹

theorem Spanning.detects {h : Bond} {G : Frame} (hg : Spanning h G)
    (X : Site) (cm : ∀ i j, ⁅cut h i j, X⁆ = 0) : Scalar X := by
  have z (n : Fin 5) : ⁅G n,X⁆ = 0 := by
    obtain ⟨U, u⟩ := hg.read n h
    have e := u 0 X (fun i j => by rw [Link, lie_zero, cm])
    unfold Link at e
    exact e.symm.trans (lie_zero _)
  exact hg.rigid.detects X (z 0) (z 1)

def Linked (h A B : Bond) : Prop :=
  ∀ i j k l, Link (cut h i j) (cut A i j) (cut h k l) (cut B k l)

theorem Spanning.proportional {h : Bond} {G : Frame} (hg : Spanning h G)
    {A B : Bond} (eq : Linked h A B) :
    ∃ c : ℂ, Lower (A - c • h) ∧ Lower (B - c • h) := by
  choose U hu using fun i => hg.read i A
  choose V hv using fun i => hg.read i B
  have test i j : Link (G i) (U i) (G j) (V j) :=
    hu i _ _ fun k l => (hv j _ _ fun m n => (eq k l m n).swap).swap
  obtain ⟨c,u,v⟩ := hg.rigid.fixes U V test
  have z (k l : Fin 3) : Scalar (cut B k l - c • cut h k l) :=
    hg.rigid.detects _
      ((hu 0 _ _ fun i j => eq i j k l).propagate u)
      ((hu 1 _ _ fun i j => eq i j k l).propagate v)
  refine ⟨c, lower_of_cut _ ?_, lower_of_cut _ ?_⟩
  · intro i j
    rw [cut_sub, cut_smul]
    exact hg.detects _ fun k l => (eq i j k l).swap.propagate (z k l)
  · intro i j
    rw [cut_sub, cut_smul]
    exact z i j

end

end Lean4QIntegrability.Results.SpinOneNearestNeighbor.NoHigherLocalCharges.Axial
