module

public import Lean4QIntegrability.Core.Blockade.Compression
public import Lean4QIntegrability.Core.Lattice.Locality

@[expose] public section

namespace Lean4QIntegrability.Blockade
noncomputable section

variable {L : ℕ} {b : Boundary}

/-- The image of the full-chain local space. A representative need not preserve legality. -/
def localSpace (b : Boundary) (L k : ℕ) : Submodule ℂ (Phys b L) :=
  (Chain.rangeLE (Fin 2) b L k).map (compress b L)

variable {k r : ℕ}

theorem one_mem_localSpace : (1 : Phys b L) ∈ localSpace b L k :=
  ⟨1, Chain.one_mem_rangeLE, compress_one⟩

theorem localSpace_mono (h : k ≤ r) : localSpace b L k ≤ localSpace b L r :=
  Submodule.map_mono (Chain.rangeLE_mono h)

private theorem empty_block (e : Fin 0 ↪ Fin L) (A : Op (Fin 2) (Fin 0)) :
    ∃ c : ℂ, Op.embed e A = c • (1 : Op (Fin 2) (Fin L)) := by
  let z : Bits 0 := Fin.elim0
  have hA : A = A z z • (1 : Op (Fin 2) (Fin 0)) := by
    ext x y
    rw [Subsingleton.elim x z, Subsingleton.elim y z]
    simp
  exact ⟨A z z, by rw [← Op.embed_one e, ← Op.embed_smul, ← hA]⟩

/-- Range zero leaves only scalar multiples of the physical identity. -/
theorem localSpace_zero :
    localSpace b L 0 = Submodule.span ℂ {(1 : Phys b L)} := by
  apply le_antisymm
  · rw [localSpace, Chain.rangeLE, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨Q, (hQ | ⟨m, h, hm, j, _, A, rfl⟩), rfl⟩
    · rw [Set.mem_singleton_iff.mp hQ, compress_one]
      exact Submodule.mem_span_singleton_self _
    · obtain rfl := Nat.eq_zero_of_le_zero hm
      obtain ⟨c, hc⟩ := empty_block (Chain.shift j h) A
      rw [hc, map_smul, compress_one]
      exact Submodule.mem_span_singleton.mpr ⟨c, rfl⟩
  · exact (Submodule.span_singleton_le_iff_mem ..).mpr one_mem_localSpace

private theorem full_block (h : 0 < L) (A : Op (Fin 2) (Fin L)) :
    Op.embed (Chain.shift ⟨0, h⟩ le_rfl) A = A := by
  have hi (i : Fin L) : Chain.shift (⟨0, h⟩ : Fin L) le_rfl i = i :=
    Fin.ext (by simp [Nat.mod_eq_of_lt i.isLt])
  ext x y
  rw [Op.embed_apply, ite_eq_left (fun i hn => absurd (hi i) (hn i))]
  have eq (z : Bits L) : z ∘ Chain.shift (⟨0, h⟩ : Fin L) le_rfl = z :=
    funext fun i => congrArg z (hi i)
  rw [eq, eq]

/-- Every physical matrix is the compression of a whole-chain block. -/
theorem localSpace_top (h : 0 < L) (hk : L ≤ k) : localSpace b L k = ⊤ := by
  have hj : (⟨0, h⟩ : Fin L) ∈ b.starts L L := by cases b <;> simp [Boundary.starts]
  apply top_unique
  intro Q _
  refine ⟨_, Chain.embed_shift_mem_rangeLE le_rfl hk hj
    (inclusion b L * Q * (inclusion b L).conjTranspose), ?_⟩
  rw [full_block, compress_extend]

end
end Lean4QIntegrability.Blockade
