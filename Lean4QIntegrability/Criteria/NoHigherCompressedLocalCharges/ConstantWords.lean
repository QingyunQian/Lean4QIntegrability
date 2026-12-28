module

public import Lean4QIntegrability.Criteria.NoHigherCompressedLocalCharges.Basic

@[expose] public section

namespace Lean4QIntegrability.NoHigherCompressedLocalCharges.ConstantWords
noncomputable section

/-- Retain the three configurations with the same symbol at every site. -/
abbrev Word (L : ℕ) := {x : Fin L → Fin 3 // ∀ i j, x i = x j}

variable {L : ℕ}

def constant (a : Fin 3) : Word L := ⟨fun _ => a, fun _ _ => rfl⟩

private theorem read (x : Word L) (i : Fin L) : constant (x.val i) = x :=
  Subtype.ext (funext fun j => x.property i j)

private theorem distinct (h : 0 < L) {a b : Fin 3} (ne : a ≠ b) :
    constant (L := L) a ≠ constant b :=
  fun eq => ne (congrFun (congrArg Subtype.val eq) ⟨0, h⟩)

def energy (x : Word L) : ℂ := if x = constant 2 then 1 else 0

def inclusion (L : ℕ) : Matrix (Fin L → Fin 3) (Word L) ℂ :=
  (1 : Op (Fin 3) (Fin L)).submatrix id Subtype.val

/-- The first two constant words have energy zero and the third has energy one. -/
abbrev family : PhysicalChainFamily .periodic where
  dim := 3
  sizes := {L | 0 < L}
  positive _ h := h
  labels L _ := .selected (fun x => ∀ i j, x i = x j) inferInstance
  J L _ := inclusion L
  isometry L _ := by
    change (inclusion L).conjTranspose * inclusion L = (1 : Matrix (Word L) (Word L) ℂ)
    ext x y
    simp [inclusion, Matrix.mul_apply, Matrix.one_apply, Subtype.val_inj]
  hamiltonian _ _ := Matrix.diagonal energy

private theorem compressed (h : L ∈ family.sizes) (A : Op (Fin 3) (Fin L)) (x y : Word L) :
    family.compress L h A x y = A x.val y.val := by
  change Physical.compress (inclusion L) A x y = _
  simp [Physical.compress_apply, inclusion, Matrix.mul_apply, Matrix.one_apply]

/-- A proper interval misses at least one site. Its complement distinguishes
every pair of distinct constant words. -/
private theorem diagonal_of_short {k : ℕ} (hk : k < L) {h : L ∈ family.sizes}
    {Q : family.Phys L h} (mem : Q ∈ family.localSpace L h k)
    (x y : Word L) (ne : x ≠ y) : Q x y = 0 := by
  obtain ⟨A, hA, rfl⟩ := mem
  refine (compressed h A x y).trans ?_
  change A ∈ Chain.rangeLE (Fin 3) .periodic L k at hA
  induction hA using Submodule.span_induction with
  | mem A hA =>
    rcases hA with hA | ⟨m, hm, le, j, _, M, rfl⟩
    · obtain rfl : A = 1 := hA
      simp [Subtype.val_inj, ne]
    · rw [Op.embed_apply]
      apply ite_eq_right
      intro agree
      have onto : Function.Surjective (Chain.shift j hm) := by
        intro i
        by_contra bad
        have eq := agree i (not_exists.mp bad)
        exact ne ((read x i).symm.trans ((congrArg constant eq).trans (read y i)))
      have bound := Fintype.card_le_of_surjective _ onto
      simp only [Fintype.card_fin] at bound
      omega
  | zero => rfl
  | add A B _ _ ha hb => simp [Matrix.add_apply, ha, hb]
  | smul a A _ ha => simp [Matrix.smul_apply, ha]

/-- One site reads the common symbol and thus implements every diagonal operator. -/
private theorem one_site {h : L ∈ family.sizes} (Q : family.Phys L h)
    (diag : ∀ x y : Word L, x ≠ y → Q x y = 0) : Q ∈ family.localSpace L h 1 := by
  let M : Op (Fin 3) (Fin 1) := Matrix.of fun s t => Q (constant (s 0)) (constant (t 0))
  let j : Fin L := ⟨0, h⟩
  have fit : 1 ≤ L := h
  refine ⟨Op.embed (Chain.shift j fit) M, Chain.embed_shift_mem_rangeLE fit le_rfl
    (Finset.mem_univ j) M, ?_⟩
  apply Matrix.ext
  intro (x : Word L) (y : Word L)
  refine (compressed h (Op.embed (Chain.shift j fit) M) x y).trans ?_
  rw [Op.embed_apply]
  split
  · simp only [M, Matrix.of_apply, Function.comp_apply, read]
  · exact (diag x y (by rintro rfl; simp_all)).symm

private theorem zero_range {h : L ∈ family.sizes} {Q : family.Phys L h}
    (mem : Q ∈ family.localSpace L h 0) (x y : Word L) : Q x x = Q y y := by
  obtain ⟨A, hA, rfl⟩ := mem
  refine (compressed h A x x).trans (Eq.trans ?_ (compressed h A y y).symm)
  change A ∈ Chain.rangeLE (Fin 3) .periodic L 0 at hA
  induction hA using Submodule.span_induction with
  | mem A hA =>
    rcases hA with hA | ⟨m, hm, le, j, _, M, rfl⟩
    · obtain rfl : A = 1 := hA
      simp
    · obtain rfl : m = 0 := by omega
      simp [Op.embed_apply, show x.val ∘ Chain.shift j hm = y.val ∘ Chain.shift j hm from
        Subsingleton.elim _ _]
  | zero => rfl
  | add A B _ _ ha hb => simp [Matrix.add_apply, ha, hb]
  | smul a A _ ha => simp [Matrix.smul_apply, ha]

theorem interactionRange : Locality.IsInteractionRange family.sizes family.withinRange 1 := by
  refine ⟨⟨0, fun L hL _ => one_site _ ?_⟩, ?_⟩
  · intro x y ne
    change Matrix.diagonal energy x y = 0
    exact Matrix.diagonal_apply_ne _ ne
  · rintro k ⟨B, bound⟩
    by_contra! hk
    obtain rfl : k = 0 := by omega
    have mem := bound (B + 1) (Nat.zero_lt_succ B) (Nat.le_succ B)
    have eq := zero_range mem (constant 0) (constant 2)
    change Matrix.diagonal energy (constant (L := B + 1) 0) (constant 0) =
      Matrix.diagonal energy (constant 2) (constant 2) at eq
    simp [energy, distinct (Nat.zero_lt_succ B) (by decide : (0 : Fin 3) ≠ 2)] at eq

theorem applicable : periodic.applicable family := by
  refine ⟨by decide, fun m => ⟨m + 1, Nat.zero_lt_succ m, Nat.le_succ m⟩,
    fun _ _ => ⟨constant 0⟩, ?_, 1, interactionRange.1⟩
  intro L h
  change (Matrix.diagonal (energy (L := L))).IsHermitian
  rw [Matrix.IsHermitian]
  ext x y
  by_cases hxy : x = y
  · subst y
    simp [energy]
  · simp [hxy, Ne.symm hxy]

private theorem full_range {h : L ∈ family.sizes} (Q : family.Phys L h) :
    Q ∈ family.localSpace L h L := by
  let j : Fin L := ⟨0, h⟩
  let M : Op (Fin 3) (Fin L) := Matrix.of fun s t => Q (constant (s j)) (constant (t j))
  refine ⟨Op.embed (Chain.shift j le_rfl) M, Chain.embed_shift_mem_rangeLE le_rfl le_rfl
    (Finset.mem_univ j) M, ?_⟩
  apply Matrix.ext
  intro (x : Word L) (y : Word L)
  refine (compressed h (Op.embed (Chain.shift j le_rfl) M) x y).trans ?_
  have agrees : ∀ i, (∀ a, Chain.shift j le_rfl a ≠ i) → x.val i = y.val i := by
    intro i outside
    obtain ⟨a, ha⟩ := Finite.surjective_of_injective (Chain.shift j le_rfl).injective i
    exact (outside a ha).elim
  rw [Op.embed_apply, ite_eq_left agrees]
  simp only [M, Matrix.of_apply, Function.comp_apply, read]

/-- A Hermitian matrix mixing the two degenerate words requires every site. -/
theorem full_charge (h : L ∈ family.sizes) :
    ∃ Q : family.Phys L h, Q.IsHermitian ∧ Commute (family.hamiltonian L h) Q ∧
      (family.locality L h).ExactRange Q L := by
  let Q : Matrix (Word L) (Word L) ℂ :=
    Matrix.of fun x y => if x = constant 2 ∨ y = constant 2 then 0 else 1
  have pos : 0 < L := h
  refine ⟨Q, ?_, ?_, pos, full_range Q, ?_⟩
  · change Q.IsHermitian
    rw [Matrix.IsHermitian]
    ext x y
    simp [Q, or_comm]
  · change Commute (Matrix.diagonal energy) Q
    rw [commute_iff_eq]
    ext x y
    rw [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hx : x = constant 2 <;> by_cases hy : y = constant 2 <;>
      simp [Q, energy, hx, hy]
  · intro low
    have zero : Q (constant 0) (constant 1) = 0 :=
      diagonal_of_short (h := h) (by omega : L - 1 < L) low (constant 0) (constant 1)
        (distinct pos (by decide))
    simp [Q, distinct pos (by decide : (0 : Fin 3) ≠ 2),
      distinct pos (by decide : (1 : Fin 3) ≠ 2)] at zero

/-- For every higher range k, the smallest possible length threshold is k + 1. -/
theorem threshold_iff {k : ℕ} (hk : 1 < k) (B : ℕ) :
    (∀ N (h : N ∈ family.sizes), B ≤ N → ∀ Q ∈ family.localSpace N h k,
      Commute (family.hamiltonian N h) Q → Q ∈ family.localSpace N h 1) ↔ k < B := by
  constructor
  · intro bound
    by_contra! small
    have h : k ∈ family.sizes := Nat.zero_lt_of_lt hk
    obtain ⟨Q, _, comm, exact⟩ := full_charge h
    have low := bound k h small Q exact.2.1 comm
    exact (Nat.not_le_of_lt hk) (exact.mem_iff (l := 1) |>.mp low)
  · exact fun large _ _ h Q mem _ => one_site Q (diagonal_of_short (large.trans_le h) mem)

theorem satisfies : periodic.property family :=
  ⟨1, interactionRange, fun k hk => ⟨k + 1, (threshold_iff hk _).mpr (Nat.lt_succ_self k)⟩⟩

/-- Exchanging the length threshold and the range quantifier rejects this family. -/
theorem no_uniform_threshold :
    ¬ ∃ r, Locality.IsInteractionRange family.sizes family.withinRange r ∧
      ∃ B : ℕ, ∀ k : ℕ, r < k → ∀ N (h : N ∈ family.sizes), B ≤ N →
        ∀ Q ∈ family.localSpace N h k, Commute (family.hamiltonian N h) Q →
          Q ∈ family.localSpace N h r := by
  rintro ⟨r, hr, B, bound⟩
  obtain rfl := hr.unique interactionRange
  have hk : 1 < B + 2 := by omega
  have impossible := (threshold_iff hk B).mp (bound _ hk)
  omega

end
end Lean4QIntegrability.NoHigherCompressedLocalCharges.ConstantWords
