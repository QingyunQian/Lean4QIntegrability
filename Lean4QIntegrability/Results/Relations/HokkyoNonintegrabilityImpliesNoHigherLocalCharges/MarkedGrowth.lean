module

public import Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.EndWords
public import Lean4QIntegrability.Knowledge.Pauli.Window

/-! The two boundary brackets of a physical density induce matrix
multiplication on each of its highest-coefficient tables. -/

@[expose] public section

namespace Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Highest

open LocalCoordinates EndWords
attribute [local instance] LieRing.ofAssociativeRing

variable {d n N : ℕ}

noncomputable def leftKernel (hd : 0 < d) (h : Op (Fin d) (Fin 2)) (z : Letter d) :
    EndpointTables.Slice (StrictIndex d) := fun i j =>
  coeff (siteBasis hd) (pair (.inr i) z) (leftPair h (siteBasis hd (.inr j)))

noncomputable def rightKernel (hd : 0 < d) (h : Op (Fin d) (Fin 2)) (z : Letter d) :
    EndpointTables.Slice (StrictIndex d) := fun i j =>
  coeff (siteBasis hd) (pair z (.inr j)) (rightPair h (siteBasis hd (.inr i)))

private theorem front (a b : StrictIndex d) (m : Fin (n + 1) → Letter d) (j : Fin (n + 1)) :
    labels a m b j.castSucc.succ = m j := by
  change snoc m (.inr b) j.castSucc = _
  simp [snoc]

private theorem tail_shape (a b c : StrictIndex d) (m : Fin (n + 1) → Letter d)
    (v : Fin (n + 2) → Letter d) :
    v = labels c (Fin.tail m) b ↔ v 0 = .inr c ∧ Fin.tail v = Fin.tail (Fin.tail (labels a m b)) := by
  have same : Fin.tail (labels c (Fin.tail m) b) = Fin.tail (Fin.tail (labels a m b)) := by
    funext j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · change snoc (Fin.tail m) (.inr b) (Fin.last n) = snoc m (.inr b) (Fin.last (n + 1))
      simp [snoc]
    · change snoc (Fin.tail m) (.inr b) i.castSucc = snoc m (.inr b) i.succ.castSucc
      rw [snoc, Fin.snoc_castSucc, snoc, Fin.snoc_castSucc]
      rfl
  rw [← same]
  constructor
  · rintro rfl; exact ⟨rfl,rfl⟩
  · rintro ⟨head,tail⟩
    rw [← Fin.cons_self_tail v, head, tail]
    rfl

private theorem init_shape (a b c : StrictIndex d) (m : Fin (n + 1) → Letter d)
    (v : Fin (n + 2) → Letter d) :
    v = labels a (Fin.init m) c ↔ v (Fin.last (n + 1)) = .inr c ∧
      Fin.init v = Fin.init (Fin.init (labels a m b)) := by
  have same : Fin.init (labels a (Fin.init m) c) = Fin.init (Fin.init (labels a m b)) := by
    funext j
    refine Fin.cases rfl (fun i => ?_) j
    change snoc (Fin.init m) (.inr c) i.castSucc = snoc m (.inr b) i.castSucc.castSucc
    simp [snoc, Fin.init]
  rw [← same]
  constructor
  · rintro rfl; exact ⟨labels_last ..,rfl⟩
  · rintro ⟨last,rest⟩
    rw [← Fin.snoc_init_self v, last, rest, ← labels_last a (Fin.init m) c, Fin.snoc_init_self]

theorem left_coeff (hd : 0 < d) (h : Op (Fin d) (Fin 2)) (A : Op (Fin d) (Fin (n + 2)))
    (m : Fin (n + 1) → Letter d) (a b : StrictIndex d) :
    coeff (siteBasis hd) (labels a m b) (growLeft h A) =
      ∑ c, leftKernel hd h (m 0) a c * coeff (siteBasis hd) (labels c (Fin.tail m) b) A := by
  classical
  have mem : A ∈ Submodule.span ℂ (Set.range (word (N := n + 2) (siteBasis hd))) := by rw [span_words]; trivial
  induction mem using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨v,rfl⟩ := ha
    rw [left_word]
    simp only [coeff_word, tail_shape a b _ m v, labels_zero, leftKernel]
    change coeff _ (pair (.inr a) (labels a m b (0 : Fin (n + 1)).castSucc.succ)) _ * _ = _
    rw [front]
    by_cases same : Fin.tail v = Fin.tail (Fin.tail (labels a m b))
    · cases hv : v 0 with
      | inl v0 => cases v0; simp [same]
      | inr i => simp [same]
    · simp [same]
  | zero => simp [growLeft]
  | add X Y _ _ hx hy =>
    simpa only [growLeft, Op.embed_add, lie_add, map_add, mul_add, Finset.sum_add_distrib] using congrArg₂ (· + ·) hx hy
  | smul c X _ hx =>
    simpa only [growLeft, Op.embed_smul, lie_smul, map_smul, smul_eq_mul, Finset.mul_sum, mul_left_comm] using congrArg (c * ·) hx

theorem right_coeff (hd : 0 < d) (h : Op (Fin d) (Fin 2)) (A : Op (Fin d) (Fin (n + 2)))
    (m : Fin (n + 1) → Letter d) (a b : StrictIndex d) :
    coeff (siteBasis hd) (labels a m b) (growRight h A) =
      ∑ c, coeff (siteBasis hd) (labels a (Fin.init m) c) A * rightKernel hd h (m (Fin.last n)) c b := by
  classical
  have mem : A ∈ Submodule.span ℂ (Set.range (word (N := n + 2) (siteBasis hd))) := by rw [span_words]; trivial
  induction mem using Submodule.span_induction with
  | mem A ha =>
    obtain ⟨v,rfl⟩ := ha
    rw [right_word]
    simp only [coeff_word, init_shape a b _ m v, labels_last, rightKernel]
    change coeff _ (pair (labels a m b (Fin.last n).castSucc.succ) (.inr b)) _ * _ = _
    rw [front]
    by_cases same : Fin.init v = Fin.init (Fin.init (labels a m b))
    · cases hv : v (Fin.last (n + 1)) with
      | inl v0 => cases v0; simp [same]
      | inr i => simp [same]
    · simp [same]
  | zero => simp [growRight]
  | add X Y _ _ hx hy =>
    simpa only [growRight, Op.embed_add, add_lie, map_add, add_mul, Finset.sum_add_distrib] using congrArg₂ (· + ·) hx hy
  | smul c X _ hx =>
    simpa only [growRight, Op.embed_smul, smul_lie, map_smul, smul_eq_mul, Finset.mul_sum, mul_assoc] using congrArg (c * ·) hx

noncomputable def next (N : ℕ) : Fin N ≃ Fin N :=
  Equiv.ofBijective (fun s : Fin N => Chain.offset s 1)
    (Finite.injective_iff_bijective.mp fun s t h => (offset_start_injective 1 s t).mp h)

theorem read_left (hd : 0 < d) (h : Op (Fin d) (Fin 2)) (A : Density d N (n + 2)) :
    read hd (fun s => growLeft h (A (next N s))) =
      EndpointTables.left (next N) (leftKernel hd h) n (read hd A) := by
  funext s m a b
  exact left_coeff hd h (A (next N s)) m a b

theorem read_right (hd : 0 < d) (h : Op (Fin d) (Fin 2)) (A : Density d N (n + 2)) :
    read hd (fun s => growRight h (A s)) = EndpointTables.right (rightKernel hd h) n (read hd A) := by
  funext s m a b
  exact right_coeff hd h (A s) m a b

end Lean4QIntegrability.Results.Relations.HokkyoNonintegrabilityImpliesNoHigherLocalCharges.Highest
