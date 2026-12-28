import Lean4QIntegrability.Criteria.ConstrainedReshetikhinCondition.Basic
import Lean4QIntegrability.Knowledge.Pauli.Locality
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

open Lean4QIntegrability
namespace ReviewChecks
noncomputable section

def refApplicable : PhysicalChainFamily .periodic → Prop :=
  fun H : PhysicalChainFamily .periodic =>
  ∃ F : BlockadeFamily .periodic, F.toPhysical = H ∧
    (∀ M : ℕ, ∃ L : ℕ, L ∈ F.sizes ∧ M ≤ L) ∧
    (∀ (L : ℕ) (hL : L ∈ F.sizes), (F.hamiltonian L hL).IsHermitian ∧ F.hamiltonian L hL ∈ Blockade.localSpace .periodic L 4) ∧
    (let I₂ := Pauli.I.matrix
     let X := Pauli.X.matrix
     let Y := Pauli.Y.matrix
     let Z := Pauli.Z.matrix
     let P := (2⁻¹ : ℂ) • (I₂ + Z)
     let n := (2⁻¹ : ℂ) • (I₂ - Z)
     let word := fun (s : ℕ) (w : List (Matrix (Fin 2) (Fin 2) ℂ)) => Op.tensor (fun i : Fin s => w.getD i.val I₂)
     let A := fun s : ℕ => Submodule.span ℂ {a : Op (Fin 2) (Fin s) | a = word s [] ∨ a = word s [P] ∨ a = word s [P,P] ∨ ∃ w : List Pauli, 1 ≤ w.length ∧ w.length + 2 ≤ s ∧ a = word s ([P] ++ w.map Pauli.matrix ++ [P])}
     let D := fun (s L : ℕ) (hs : s ≤ L) (a : Op (Fin 2) (Fin s)) => Blockade.compress .periodic L (Chain.translationSum .periodic hs a)
     ∃ (r : ℕ) (h : Op (Fin 2) (Fin r)),
       (∃ (u v t : ℝ), let base := (u : ℂ) • word r [P,P,P] + (v : ℂ) • word r [P,X,P] + (t : ℂ) • word r [P,n,P]; (r = 3 ∧ v ≠ 0 ∧ h = base) ∨ (r = 4 ∧ ∃ (a b c : ℝ), (v ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ h = base + (a : ℂ) • word r [P,P,P,P] + (b : ℂ) • (word r [P,X,P,P] + word r [P,P,X,P]) + ((c : ℂ) / 2) • (word r [P,X,X,P] + word r [P,Y,Y,P]))) ∧
       ∀ (L : ℕ) (hL : L ∈ F.sizes) (hbound : 2*r ≤ L),
         (∃ e : ℝ, F.hamiltonian L hL - D r L (by omega) h = (e : ℂ) • 1) ∧
         ¬ (∃ a : Op (Fin 2) (Fin (r-1)), a ∈ A (r-1) ∧ F.hamiltonian L hL = D (r-1) L (by omega) a))

def refProperty : PhysicalChainFamily .periodic → Prop :=
  fun H : PhysicalChainFamily .periodic =>
  ∃ F : BlockadeFamily .periodic, F.toPhysical = H ∧
    (let I₂ := Pauli.I.matrix
     let X := Pauli.X.matrix
     let Y := Pauli.Y.matrix
     let Z := Pauli.Z.matrix
     let P := (2⁻¹ : ℂ) • (I₂ + Z)
     let n := (2⁻¹ : ℂ) • (I₂ - Z)
     let word := fun (s : ℕ) (w : List (Matrix (Fin 2) (Fin 2) ℂ)) => Op.tensor (fun i : Fin s => w.getD i.val I₂)
     let A := fun s : ℕ => Submodule.span ℂ {a : Op (Fin 2) (Fin s) | a = word s [] ∨ a = word s [P] ∨ a = word s [P,P] ∨ ∃ w : List Pauli, 1 ≤ w.length ∧ w.length + 2 ≤ s ∧ a = word s ([P] ++ w.map Pauli.matrix ++ [P])}
     let D := fun (s L : ℕ) (hs : s ≤ L) (a : Op (Fin 2) (Fin s)) => Blockade.compress .periodic L (Chain.translationSum .periodic hs a)
     let K := fun (r L : ℕ) (hr : r ≤ L) (h : Op (Fin 2) (Fin r)) =>
       let atSite := fun j : Fin L => Op.embed (Chain.shift j hr) h
       Blockade.compress .periodic L (∑ j : Fin L, let ahead := ∑ i : Fin (r-1), atSite (Chain.offset j (i.val+1)); atSite j * ahead - ahead * atSite j)
     ∃ (r : ℕ) (h : Op (Fin 2) (Fin r)),
       ((∃ (u v t : ℝ), let base := (u : ℂ) • word r [P,P,P] + (v : ℂ) • word r [P,X,P] + (t : ℂ) • word r [P,n,P]; (r = 3 ∧ v ≠ 0 ∧ h = base) ∨ (r = 4 ∧ ∃ (a b c : ℝ), (v ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧ h = base + (a : ℂ) • word r [P,P,P,P] + (b : ℂ) • (word r [P,X,P,P] + word r [P,P,X,P]) + ((c : ℂ) / 2) • (word r [P,X,X,P] + word r [P,Y,Y,P]))) ∧
        (∀ (L : ℕ) (hL : L ∈ F.sizes) (hbound : 2*r ≤ L), (∃ e : ℝ, F.hamiltonian L hL - D r L (by omega) h = (e : ℂ) • 1) ∧ ¬ (∃ a : Op (Fin 2) (Fin (r-1)), a ∈ A (r-1) ∧ F.hamiltonian L hL = D (r-1) L (by omega) a))) ∧
       (∃ B₁ : ℕ, ∃ hb₁ : 2*r ≤ B₁, ∀ (L : ℕ) (hL : L ∈ F.sizes) (hlong : B₁ ≤ L), ¬ (∃ a : Op (Fin 2) (Fin r), a ∈ A r ∧ K r L (by omega) h = D r L (by omega) a)) ∧
       (∃ q : Op (Fin 2) (Fin r), q ∈ A r ∧ ∃ B₂ : ℕ, ∃ hb₂ : 2*r ≤ B₂, ∀ (L : ℕ) (hL : L ∈ F.sizes) (hlong : B₂ ≤ L), let T := F.hamiltonian L hL; let d := D r L (by omega) q; let k := K r L (by omega) h; T*d - d*T = -(T*k - k*T)))

open Lean4QIntegrability.ConstrainedReshetikhinCondition

private abbrev Site := Matrix (Fin 2) (Fin 2) ℂ

private theorem empty_projector :
    (2⁻¹ : ℂ) • (Pauli.I.matrix + Pauli.Z.matrix) = P := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Pauli.matrix, P]

private theorem occupied_projector :
    (2⁻¹ : ℂ) • (Pauli.I.matrix - Pauli.Z.matrix) = n := by
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [Pauli.matrix, n]

private def word (s : ℕ) (w : List Site) : Density s :=
  Op.tensor (fun i : Fin s => w.getD i.val Pauli.I.matrix)

private def listed (s : ℕ) : Set (Density s) := {a |
  a = word s [] ∨ a = word s [P] ∨ a = word s [P,P] ∨
    ∃ w : List Pauli, 1 ≤ w.length ∧ w.length + 2 ≤ s ∧
      a = word s ([P] ++ w.map Pauli.matrix ++ [P])}

private def space (s : ℕ) := Submodule.span ℂ (listed s)

private theorem empty_word (s : ℕ) : word s [] = 1 := by
  exact PauliWord.identity_matrix s

private theorem word3 (A B C : Site) : word 3 [A,B,C] = Op.tensor ![A,B,C] := by
  unfold word
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem word4 (A B C D : Site) : word 4 [A,B,C,D] = Op.tensor ![A,B,C,D] := by
  unfold word
  congr 1
  funext i
  fin_cases i <;> rfl

private theorem word34 (A B C : Site) : word 4 [A,B,C] = Op.tensor ![A,B,C,1] := by
  unfold word
  congr 1
  funext i
  fin_cases i <;> rfl

private def extract (Q : Density 1) : Site := Matrix.of fun i j => Q ![i] ![j]

/-- Transfer the length-one Pauli spanning theorem to single-site matrices. -/
private theorem one_span (A : Site) : A ∈ Submodule.span ℂ (Set.range Pauli.matrix) := by
  let Q : Density 1 := Matrix.of fun x y => A (x 0) (y 0)
  have hQ : Q ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 1)) := by
    rw [PauliWord.span_all]
    trivial
  change extract Q ∈ _
  clear_value Q
  induction hQ using Submodule.span_induction with
  | mem B hB =>
    obtain ⟨w, rfl⟩ := hB
    apply Submodule.subset_span
    refine ⟨w 0, ?_⟩
    apply Matrix.ext
    intro i j
    simp [extract, PauliWord.matrix, PauliString.toOp]
  | zero => exact Submodule.zero_mem _
  | add B C _ _ hb hc => exact Submodule.add_mem _ hb hc
  | smul c B _ hb => exact Submodule.smul_mem _ c hb

private theorem outer_word (w : PauliWord 2) :
    word 4 [P, (w 0).matrix, (w 1).matrix, P] = outerFour w.matrix := by
  rw [word4]
  apply Matrix.ext
  intro x y
  simp [outerFour, PauliWord.matrix, PauliString.toOp, Fin.prod_univ_two, Fin.prod_univ_four,
    mul_assoc]

/-- The single Pauli slot spans every middle matrix, with or without
the final identity. -/
private theorem middle_mem (s : ℕ) (hs : s = 3 ∨ s = 4) (A : Site) :
    word s [P,A,P] ∈ space s := by
  have hA := one_span A
  induction hA using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨a, rfl⟩ := ha
    apply Submodule.subset_span
    exact Or.inr (Or.inr (Or.inr ⟨[a], by simp, by simp; omega, rfl⟩))
  | zero =>
    have hz : word s [P,0,P] = 0 := by
      rcases hs with rfl | rfl <;> apply Matrix.ext <;> intro x y <;>
        simp [word3, word34, Fin.prod_univ_three, Fin.prod_univ_four]
    rw [hz]
    exact Submodule.zero_mem _
  | add A B _ _ ha hb =>
    have he : word s [P,A+B,P] = word s [P,A,P] + word s [P,B,P] := by
      rcases hs with rfl | rfl <;> apply Matrix.ext <;> intro x y <;>
        simp [word3, word34, Fin.prod_univ_three, Fin.prod_univ_four, add_mul, mul_add]
    rw [he]
    exact Submodule.add_mem _ ha hb
  | smul c A _ ha =>
    have he : word s [P,c • A,P] = c • word s [P,A,P] := by
      rcases hs with rfl | rfl <;> apply Matrix.ext <;> intro x y <;>
        simp [word3, word34, Fin.prod_univ_three, Fin.prod_univ_four] <;> ring
    rw [he]
    exact Submodule.smul_mem _ c ha

private theorem outer_mem (Q : Density 2) : outerFour Q ∈ space 4 := by
  have hQ : Q ∈ Submodule.span ℂ (Set.range (@PauliWord.matrix 2)) := by
    rw [PauliWord.span_all]
    trivial
  induction hQ using Submodule.span_induction with
  | mem Q hq =>
    obtain ⟨w, rfl⟩ := hq
    rw [← outer_word]
    apply Submodule.subset_span
    exact Or.inr (Or.inr (Or.inr ⟨[w 0, w 1], by simp, by simp, rfl⟩))
  | zero =>
    have he : outerFour 0 = 0 := by ext x y; simp [outerFour]
    rw [he]
    exact Submodule.zero_mem _
  | add A B _ _ ha hb =>
    have he : outerFour (A+B) = outerFour A + outerFour B := by
      ext x y
      simp [outerFour, mul_add, add_mul]
    rw [he]
    exact Submodule.add_mem _ ha hb
  | smul c A _ ha =>
    have he : outerFour (c • A) = c • outerFour A := by
      ext x y
      simp [outerFour]
      ring
    rw [he]
    exact Submodule.smul_mem _ c ha

private def short (s : ℕ) : Set (Density s) :=
  {word s [], word s [P], word s [P,P]}

private theorem gen2 : generators 2 = short 2 := by
  have ha : word 2 [P] = Op.tensor ![P, 1] := by
    unfold word
    congr 1
    funext i
    fin_cases i <;> rfl
  have hb : word 2 [P,P] = Op.tensor ![P,P] := by
    unfold word
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [generators, short, empty_word, ha, hb]

private theorem gen3 : generators 3 =
    short 3 ∪ Set.range (fun A : Site => word 3 [P,A,P]) := by
  have ha : word 3 [P] = Op.tensor ![P, 1, 1] := by
    unfold word
    congr 1
    funext i
    fin_cases i <;> rfl
  have hb : word 3 [P,P] = Op.tensor ![P,P,1] := by
    unfold word
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [generators, short, empty_word, ha, hb, word3]

private theorem gen4 : generators 4 =
    (short 4 ∪ Set.range (fun A : Site => word 4 [P,A,P])) ∪ Set.range outerFour := by
  have ha : word 4 [P] = Op.tensor ![P, 1, 1, 1] := by
    unfold word
    congr 1
    funext i
    fin_cases i <;> rfl
  have hb : word 4 [P,P] = Op.tensor ![P,P,1,1] := by
    unfold word
    congr 1
    funext i
    fin_cases i <;> rfl
  simp only [generators, short, empty_word, ha, hb, word34]

private theorem short_mem {s : ℕ} {q : Density s} (hq : q ∈ short s) : q ∈ space s := by
  apply Submodule.subset_span
  rcases hq with hq | hq | hq
  · exact Or.inl hq
  · exact Or.inr (Or.inl hq)
  · exact Or.inr (Or.inr (Or.inl hq))

private theorem space_eq (s : ℕ) (hs : s = 2 ∨ s = 3 ∨ s = 4) : space s = densitySpace s := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    intro q hq
    apply Submodule.subset_span
    have hshort : short s ⊆ generators s := by
      rcases hs with rfl | rfl | rfl
      · exact gen2.symm.subset
      · rw [gen3]
        exact Set.subset_union_left
      · rw [gen4]
        exact Set.subset_union_left.trans Set.subset_union_left
    rcases hq with ha | ha | ha | ⟨w, hw, hw', rfl⟩
    · exact hshort (Or.inl ha)
    · exact hshort (Or.inr (Or.inl ha))
    · exact hshort (Or.inr (Or.inr ha))
    match w with
    | [] => simp at hw
    | [a] =>
      have hs' : s = 3 ∨ s = 4 := by simp at hw'; omega
      rcases hs' with rfl | rfl
      · rw [gen3]
        exact Or.inr ⟨a.matrix, rfl⟩
      · rw [gen4]
        exact Or.inl (Or.inr ⟨a.matrix, rfl⟩)
    | [a,b] =>
      have hs' : s = 4 := by simp at hw'; omega
      subst s
      rw [gen4]
      exact Or.inr ⟨PauliWord.matrix ![a,b], (outer_word ![a,b]).symm⟩
    | _ :: _ :: _ :: _ => simp at hw'; omega
  · apply Submodule.span_le.mpr
    intro q hq
    rcases hs with rfl | rfl | rfl
    · exact short_mem (gen2 ▸ hq)
    · rw [gen3] at hq
      rcases hq with hq | ⟨a, rfl⟩
      · exact short_mem hq
      · exact middle_mem _ (Or.inl rfl) a
    · rw [gen4] at hq
      rcases hq with (hq | ⟨a, rfl⟩) | ⟨A, rfl⟩
      · exact short_mem hq
      · exact middle_mem _ (Or.inr rfl) a
      · exact outer_mem A

private def form (r : ℕ) (h : Density r) : Prop :=
  ∃ u v t : ℝ,
    let X := Pauli.X.matrix
    let Y := Pauli.Y.matrix
    let base := (u : ℂ) • word r [P,P,P] + (v : ℂ) • word r [P,X,P] +
      (t : ℂ) • word r [P,n,P]
    (r = 3 ∧ v ≠ 0 ∧ h = base) ∨
    (r = 4 ∧ ∃ a b c : ℝ, (v ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) ∧
      h = base + (a : ℂ) • word r [P,P,P,P] +
        (b : ℂ) • (word r [P,X,P,P] + word r [P,P,X,P]) +
        ((c : ℂ) / 2) • (word r [P,X,X,P] + word r [P,Y,Y,P]))

private theorem form_iff (r : ℕ) (h : Density r) : HamiltonianForm r h ↔ form r h := by
  match r with
  | 0 | 1 | 2 | _ + 5 => simp [HamiltonianForm, form]
  | 3 => simp [HamiltonianForm, form, three, word3]
  | 4 =>
    have hn (a b c : ℝ) : (a,b,c) ≠ (0,0,0) ↔ a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0 := by
      simp only [ne_eq, Prod.mk.injEq, not_and_or]
    simp only [HamiltonianForm, form, four, word34, word4, hn]
    simp

private theorem form_range {r} {h : Density r} (hf : form r h) : r = 3 ∨ r = 4 := by
  obtain ⟨_, _, _, h₃ | h₄⟩ := hf
  · exact Or.inl h₃.1
  · exact Or.inr h₄.1

private def inSpace {s L : ℕ} (hL : s ≤ L) (Q : Blockade.Phys .periodic L) : Prop :=
  ∃ a ∈ space s, Q = densitySum hL a

private theorem inSpace_iff {s L : ℕ} (hs : s = 2 ∨ s = 3 ∨ s = 4)
    (hL : s ≤ L) (Q : Blockade.Phys .periodic L) : inSpace hL Q ↔ InRange hL Q := by
  unfold inSpace InRange
  rw [space_eq s hs]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

private def representation (B : BlockadeFamily .periodic) (r : ℕ) (h : Density r) : Prop :=
  form r h ∧
  ∀ L (hL : L ∈ B.sizes) (_ : 2 * r ≤ L),
    (∃ c : ℝ, B.hamiltonian L hL - densitySum (by omega) h = (c : ℂ) • 1) ∧
    ¬ inSpace (show r - 1 ≤ L by omega) (B.hamiltonian L hL)

private theorem representation_iff (B : BlockadeFamily .periodic) (r : ℕ) (h : Density r) :
    representation B r h ↔ Represents B r h := by
  unfold representation Represents
  rw [form_iff]
  apply and_congr_right
  intro hf
  have hr := form_range hf
  have hs : r - 1 = 2 ∨ r - 1 = 3 ∨ r - 1 = 4 := by omega
  simp only [inSpace_iff hs]

private def higher (B : BlockadeFamily .periodic) (r : ℕ) (h : Density r) : Prop :=
  ∃ t : ℕ, ∃ _ : 2 * r ≤ t, ∀ L (_ : L ∈ B.sizes) (_ : t ≤ L),
    ¬ inSpace (show r ≤ L by omega) (commutatorSum (show r ≤ L by omega) h)

private def correctable (B : BlockadeFamily .periodic) (r : ℕ) (h : Density r) : Prop :=
  ∃ q ∈ space r, ∃ t : ℕ, ∃ _ : 2 * r ≤ t, ∀ L (hL : L ∈ B.sizes) (_ : t ≤ L),
    ⁅B.hamiltonian L hL, densitySum (show r ≤ L by omega) q⁆ =
      -⁅B.hamiltonian L hL, commutatorSum (show r ≤ L by omega) h⁆

private theorem pair_iff (B : BlockadeFamily .periodic) (r : ℕ) (h : Density r) :
    (representation B r h ∧ higher B r h ∧ correctable B r h) ↔
    (Represents B r h ∧ Higher B r h ∧ Correctable B r h) := by
  rw [← representation_iff]
  apply and_congr_right
  intro hr
  have hs := Or.inr (a := r = 2) (form_range hr.1)
  simp only [higher, Higher, correctable, Correctable, inSpace_iff hs, space_eq r hs]

theorem applicableIff (H : PhysicalChainFamily .periodic) :
    periodic.applicable H ↔ refApplicable H := by
  unfold refApplicable
  dsimp only
  simp only [empty_projector, occupied_projector]
  change Applicable H ↔ ∃ B : BlockadeFamily .periodic, B.toPhysical = H ∧
    (∀ m : ℕ, ∃ L ∈ B.sizes, m ≤ L) ∧
    (∀ L (hL : L ∈ B.sizes), (B.hamiltonian L hL).IsHermitian ∧
      B.hamiltonian L hL ∈ Blockade.localSpace .periodic L 4) ∧
    ∃ r h, representation B r h
  unfold Applicable
  simp only [representation_iff]
  exact exists_congr fun _ => and_congr_left' eq_comm

theorem propertyIff (H : PhysicalChainFamily .periodic) :
    periodic.property H ↔ refProperty H := by
  unfold refProperty
  dsimp only
  simp only [empty_projector, occupied_projector]
  change Satisfies H ↔ ∃ B : BlockadeFamily .periodic, B.toPhysical = H ∧
    ∃ r h, representation B r h ∧ higher B r h ∧ correctable B r h
  unfold Satisfies
  simp only [pair_iff]
  exact exists_congr fun _ => and_congr_left' eq_comm

end
end ReviewChecks
