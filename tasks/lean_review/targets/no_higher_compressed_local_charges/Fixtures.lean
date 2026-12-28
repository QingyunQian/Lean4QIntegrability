import Lean4QIntegrability.Criteria.NoHigherCompressedLocalCharges.Basic
import Lean4QIntegrability.Criteria.NoHigherLocalCharges.Examples
import Mathlib.Data.Fintype.EquivFin

open Lean4QIntegrability Lean4QIntegrability.NoHigherCompressedLocalCharges

namespace ReviewChecks

def ordinary : ChainFamily .periodic where
  dim := 2
  sizes := {L | 0 < L}
  positive _ h := h
  hamiltonian _ _ := 0

structure Embedding (L : ℕ) where
  labels : Physical.Labels 2 L
  J : Matrix (Fin L → Fin 2) (Physical.Basis labels) ℂ
  isometry : J.conjTranspose * J = 1

noncomputable def full (L : ℕ) : Embedding L where
  labels := .full
  J := (1 : Op (Fin 2) (Fin L))
  isometry := by
    change (1 : Op (Fin 2) (Fin L)).conjTranspose * (1 : Op (Fin 2) (Fin L)) =
      (1 : Op (Fin 2) (Fin L))
    simp

theorem selectionIsometry {L : ℕ} (p : (Fin L → Fin 2) → Prop) :
    let J : Matrix (Fin L → Fin 2) {x // p x} ℂ :=
      (1 : Op (Fin 2) (Fin L)).submatrix id Subtype.val
    J.conjTranspose * J = 1 := by
  intro J
  ext x y
  simp [J, Matrix.mul_apply, Matrix.one_apply, Matrix.submatrix_apply, Subtype.val_inj]

noncomputable def selected (L : ℕ) (p : (Fin L → Fin 2) → Prop) [DecidablePred p] :
    Embedding L where
  labels := .selected p inferInstance
  J := (1 : Op (Fin 2) (Fin L)).submatrix id Subtype.val
  isometry := selectionIsometry p

noncomputable def zeroFamily (e : ∀ L, Embedding L) : PhysicalChainFamily .periodic where
  dim := 2
  sizes := {L | 0 < L}
  positive _ h := h
  labels L _ := (e L).labels
  J L _ := (e L).J
  isometry L _ := (e L).isometry
  hamiltonian _ _ := 0

theorem zeroRange (e : ∀ L, Embedding L) :
    Locality.IsInteractionRange (zeroFamily e).sizes (zeroFamily e).withinRange 0 :=
  ⟨⟨0, fun _ _ _ => Submodule.zero_mem _⟩, fun _ _ => Nat.zero_le _⟩

/-- Except at the distinguished length, only the all-zero configuration survives. -/
noncomputable def exceptional (n : ℕ) := zeroFamily fun L =>
  if L = n then full L else selected L (fun x => x = fun _ => 0)

noncomputable def short := exceptional 1
noncomputable def candidate := exceptional 2

noncomputable def empty := zeroFamily fun L => selected L (fun _ => False)

theorem emptyAtOne : ¬ Nonempty (empty.Basis 1 Nat.zero_lt_one) :=
  fun ⟨x⟩ => x.property

/-- The first-site projector onto zero separates the two constant strings. -/
theorem projectorException (L : ℕ) (h : L ∈ ordinary.sizes) :
    ∃ Q ∈ ordinary.toPhysical.localSpace L h 1,
      Q ∉ ordinary.toPhysical.localSpace L h 0 := by
  simp only [ordinary.toPhysical_localSpace L h]
  let A : Op (Fin 2) (Fin 1) := Matrix.of fun s t => if s 0 = 0 ∧ t 0 = 0 then 1 else 0
  let j : Fin L := ⟨0, h⟩
  have hL : 0 < L := h
  have start : j ∈ Boundary.periodic.starts L 1 := by simp [Boundary.starts]
  refine ⟨Op.embed (Chain.shift j hL) A, Chain.embed_shift_mem_rangeLE hL le_rfl start A, ?_⟩
  have constant (Q : Op (Fin 2) (Fin L)) (hz : Q ∈ Chain.rangeLE (Fin 2) .periodic L 0)
      (x y : Fin L → Fin 2) : Q x x = Q y y := by
    induction hz using Submodule.span_induction with
    | mem B hB =>
      rcases hB with hB | ⟨m, hm, le, s, _, C, rfl⟩
      · obtain rfl : B = 1 := hB
        simp
      · obtain rfl : m = 0 := by omega
        simp [Op.embed_apply, show x ∘ Chain.shift s hm = y ∘ Chain.shift s hm from
          Subsingleton.elim _ _]
    | zero => rfl
    | add B C _ _ hb hc => simp [Matrix.add_apply, hb, hc]
    | smul a B _ hb => simp [Matrix.smul_apply, hb]
  intro hzero
  have eq := constant (Op.embed (Chain.shift j hL) A) hzero (fun _ => 0) (fun _ => 1)
  simp [Op.embed_apply, A] at eq

theorem shortException :
    ∃ Q ∈ short.localSpace 1 Nat.zero_lt_one 1,
      Q ∉ short.localSpace 1 Nat.zero_lt_one 0 :=
  projectorException 1 Nat.zero_lt_one

theorem candidateException :
    ∃ Q ∈ candidate.localSpace 2 (Nat.succ_pos 1) 1,
      Q ∉ candidate.localSpace 2 (Nat.succ_pos 1) 0 :=
  projectorException 2 (Nat.succ_pos 1)

/-- On a line the only physical matrices are scalar. -/
theorem scalarMem (H : PhysicalChainFamily .periodic) (L : ℕ) (hL : L ∈ H.sizes)
    (hne : Nonempty (H.Basis L hL)) (sub : Subsingleton (H.Basis L hL))
    (Q : H.Phys L hL) : Q ∈ H.localSpace L hL 0 := by
  obtain ⟨i⟩ := hne
  have scalar : Q = Q i i • (1 : H.Phys L hL) := by
    ext x y
    rw [sub.elim x i, sub.elim y i, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one]
  rw [scalar]
  exact Submodule.smul_mem _ _ (H.one_mem_localSpace L hL _)

/-- The embedded vacuum line with Hamiltonian i times the identity. -/
noncomputable def imaginary : PhysicalChainFamily .periodic :=
  { zeroFamily (fun L => selected L (fun x => x = fun _ => 0)) with
    hamiltonian := fun _ _ => Complex.I • (1 : _) }

theorem imaginaryNonempty (L : ℕ) (hL : L ∈ imaginary.sizes) :
    Nonempty (imaginary.Basis L hL) :=
  ⟨⟨fun _ => (0 : Fin 2), rfl⟩⟩

theorem imaginarySubsingleton (L : ℕ) (hL : L ∈ imaginary.sizes) :
    Subsingleton (imaginary.Basis L hL) :=
  ⟨fun x y => Subtype.ext (x.property.trans y.property.symm)⟩

theorem imaginaryRange : Locality.IsInteractionRange imaginary.sizes imaginary.withinRange 0 :=
  ⟨⟨0, fun L hL _ => Submodule.smul_mem _ Complex.I (imaginary.one_mem_localSpace L hL 0)⟩,
    fun _ _ => Nat.zero_le _⟩

theorem imaginaryNotHermitian :
    ¬ (imaginary.hamiltonian 1 Nat.zero_lt_one).IsHermitian := by
  intro herm
  obtain ⟨i⟩ := imaginaryNonempty 1 Nat.zero_lt_one
  have eq := congrArg (fun A : imaginary.Phys 1 Nat.zero_lt_one => (A i i).im) herm.eq
  change (((Complex.I • (1 : imaginary.Phys 1 Nat.zero_lt_one)).conjTranspose) i i).im =
    ((Complex.I • (1 : imaginary.Phys 1 Nat.zero_lt_one)) i i).im at eq
  norm_num at eq

end ReviewChecks
