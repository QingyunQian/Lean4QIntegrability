module

public import Lean4QIntegrability.Core.Blockade.SectionTests
public import Lean4QIntegrability.Core.Blockade.SplitEnergyAverage
public import Lean4QIntegrability.Core.Blockade.SplitEnergyDecay
public import Lean4QIntegrability.Core.Blockade.SplitLogApprox
public import Lean4QIntegrability.Core.Matrix.HSSplit

/-! # Fixed tests for the transported split density on even rings -/

@[expose] public section

namespace Lean4QIntegrability
noncomputable section

open Matrix MatrixPath Blockade Filter
open scoped Matrix.Norms.L2Operator InnerProductSpace

namespace Blockade

variable {t : ℝ} {L : ℕ}

/-- Site contribution after transport at a fixed signed displacement.
Using `signedSplitLogTerm` also defines the empty-ring entry. -/
def signedSplitEnergyTerm (d : ℤ) (t : ℝ) (ht : 0 ≤ t) (L : ℕ) : Phys .periodic L :=
  let V := splitTransport (evenFlips L) (oddFlips L) t ht
  star V * signedSplitLogTerm d t L * V

theorem signedSplitEnergyTerm_apply (d : ℤ) (ht : 0 ≤ t) (pos : 0 < L) :
    signedSplitEnergyTerm d t ht L = splitEnergyTerm (signedSite d pos) t ht := by
  simp only [signedSplitEnergyTerm, signedSplitLogTerm_apply d t pos, splitEnergyTerm]

/-- The physical adjoint transport corresponds to the adjoint of the
transport on Hilbert–Schmidt columns. -/
theorem hsVector_signedSplitEnergyTerm (d : ℤ) (ht : 0 ≤ t) (L : ℕ) :
    hsVector (signedSplitEnergyTerm d t ht L) =
      Matrix.toEuclideanCLM (𝕜 := ℂ)
        (star (splitTransport (hsLie (evenFlips L)) (hsLie (oddFlips L)) t ht))
        (hsVector (signedSplitLogTerm d t L)) := by
  let V := splitTransport (evenFlips L) (oddFlips L) t ht
  have hV : V ∈ unitaryGroup _ ℂ := splitTransport_mem _ _ _ ht
  rw [← hsAd_splitTransport, star_eq_conjTranspose, ← hsAd_conjTranspose, hsAd_hsVector]
  change hsVector (star V * _ * V) = hsVector (star V * _ * (star V)⁻¹)
  rw [Matrix.inv_eq_right_inv (mem_unitaryGroup_iff'.mp hV)]

/-- The two consecutive sites are averaged before taking the translation
average. The factor `1/2` is independent of the circumference. -/
def splitEnergyPair (t : ℝ) (ht : 0 ≤ t) (L : ℕ) : Phys .periodic L :=
  (1 / 2 : ℝ) • (signedSplitEnergyTerm 0 t ht L + signedSplitEnergyTerm 1 t ht L)

theorem splitEnergyPair_eq (ht : 0 ≤ t) [NeZero L] (large : 2 ≤ L) :
    splitEnergyPair t ht L =
      (1 / 2 : ℝ) • (splitEnergyTerm (0 : Fin L) t ht + splitEnergyTerm (1 : Fin L) t ht) := by
  have a : signedSite 0 (by omega : 0 < L) = (0 : Fin L) := by
    have eq := signedSite_nat 0 (by omega : 0 < L)
    rw [Int.natCast_zero] at eq
    exact eq.trans (Fin.ext (by simp))
  have b : signedSite 1 (by omega : 0 < L) = (1 : Fin L) := by
    have eq := signedSite_nat 1 (by omega : 1 < L)
    rw [Int.natCast_one] at eq
    exact eq.trans (Fin.ext ((Fin.val_one' L).trans (Nat.mod_eq_of_lt (by omega : 1 < L))).symm)
  rw [splitEnergyPair, signedSplitEnergyTerm_apply 0 ht (by omega : 0 < L),
    signedSplitEnergyTerm_apply 1 ht (by omega : 0 < L), a, b]

theorem pairingLimits_splitEnergyPair (ht : 0 ≤ t)
    (a : PairingLimits evenLengths bridgeSections
      (fun L => hsVector (signedSplitEnergyTerm 0 t ht L)))
    (b : PairingLimits evenLengths bridgeSections
      (fun L => hsVector (signedSplitEnergyTerm 1 t ht L))) :
    PairingLimits evenLengths bridgeSections (fun L => hsVector (splitEnergyPair t ht L)) := by
  intro y hy
  obtain ⟨v, hv⟩ := a y hy
  obtain ⟨w, hw⟩ := b y hy
  refine ⟨_, ((hv.add hw).const_mul ((1 / 2 : ℝ) : ℂ)).congr' ?_⟩
  filter_upwards with L
  simp only [splitEnergyPair, ← Complex.coe_smul, hsVector_smul, hsVector_add,
    inner_smul_right, inner_add_right]

end Blockade

namespace BlockadeFamily

/-- Local scalar limits of the two-site density suffice for quasilocality.
The exponential tail estimate includes the terminal block. The allowed
sizes can be an arbitrary subset of the even rings. -/
theorem ql_transportedLog_of_pairingLimits (H : BlockadeFamily .periodic)
    (even : ∀ L ∈ H.sizes, Even L) {t : ℝ} (ht : 0 ≤ t) {A : H.toPhysical.OperatorFamily}
    (eqA : ∀ L hL, A L hL = transportedLog (evenFlips L) (oddFlips L) t ht)
    (tests : PairingLimits evenLengths bridgeSections
      (fun L => hsVector (splitEnergyPair t ht L))) : H.toPhysical.QL A := by
  let X : H.toPhysical.OperatorFamily := fun L _ => splitEnergyPair t ht L
  have conv := H.projectionTests_of_pairingLimits X even tests (Eventually.of_forall fun _ => rfl)
  obtain ⟨K, ρ, hK, pos, lt, bound⟩ := exists_splitEnergyPair_decay t
  refine H.ql_of_projectionTests A X 2 ?_ conv hK pos lt ?_
  · intro L hL large
    let : NeZero L := ⟨by omega⟩
    rw [H.centeredPerSite_splitEnergy L hL (even L hL) ht (eqA L hL)]
    exact congrArg (H.toPhysical.translationAverage L hL) (splitEnergyPair_eq ht large).symm
  · intro L hL large i
    let : NeZero L := ⟨by omega⟩
    change Physical.hsSquared (centeredBridgeComponent i (splitEnergyPair t ht L)) ≤ _
    rw [splitEnergyPair_eq ht large]
    have one : (1 : Fin L).val ≤ 1 := (Fin.val_one' L).trans_le (Nat.mod_le 1 L)
    exact bound (even L hL) 0 1 (by simp) one ht le_rfl i

end BlockadeFamily

end
end Lean4QIntegrability
