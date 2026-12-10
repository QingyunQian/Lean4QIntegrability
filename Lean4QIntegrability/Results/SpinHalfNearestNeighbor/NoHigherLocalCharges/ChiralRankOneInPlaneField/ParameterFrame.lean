module

public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Conditions
public import Lean4QIntegrability.Models.SpinHalfNearestNeighbor.Rank
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.ChiralRankOneInPlaneField.EndpointShape
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.OrientedFrame
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame
public import Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.Reflection

@[expose] public section

namespace Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic

open Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.SpinFrame (coordinates field_frame_of_line)
open scoped Matrix

/-- A common real energy scale multiplies the exchange and the field. -/
def scaled (r : ℝ) (p : Parameters) : Parameters := ⟨r • p.J, r • p.b⟩

private theorem pull_kernel (O A : Matrix (Fin 3) (Fin 3) ℝ) (w : Fin 3 → ℝ)
    (orth : O.transpose * O = 1) (z : (O.transpose * A * O).mulVec (O.transpose.mulVec w) = 0) :
    A.mulVec w = 0 := by
  have inv : O * O.transpose = 1 := mul_eq_one_comm.mp orth
  have undo (v : Fin 3 → ℝ) : O.mulVec (O.transpose.mulVec v) = v := by
    rw [Matrix.mulVec_mulVec, inv, Matrix.one_mulVec]
  simp only [← Matrix.mulVec_mulVec, undo] at z
  rw [← undo (A.mulVec w), z, Matrix.mulVec_zero]

/-- Every nonsymmetric rank-one exchange with a field component in its plane
has the canonical form after a common frame change and a positive energy scaling.
The two planar field coordinates cannot both vanish. -/
theorem rank_one_frame (p : Parameters) (hp : chiralRankOneInPlaneField p) :
    ∃ (O : Matrix (Fin 3) (Fin 3) ℝ) (c d s t g r : ℝ),
      O.transpose * O = 1 ∧ O.col 1 = crossProduct (O.col 2) (O.col 0) ∧
      c ^ 2 + d ^ 2 = 1 ∧ 0 < d ∧ 0 < r ∧ (s ≠ 0 ∨ t ≠ 0) ∧
      coordinates p O = scaled r (canonical c d s t g) := by
  obtain ⟨ns, rank, field⟩ := hp
  obtain ⟨i,j,pivot⟩ := rank_pos_iff_entry.mp (by omega : 0 < p.J.rank)
  let u := fun k => p.J k j
  let v := fun l => p.J i l / p.J i j
  have outer : p.J = Matrix.vecMulVec u v :=
    eq_outer_of_pivot pivot (fun a b => rank_le_one_iff_minors.mp rank.le i a j b)
  have vn : v ≠ 0 := by
    intro z
    have := congrFun z j
    simp [v, pivot] at this
  have out (t : ℝ) : u ≠ t • v := by
    intro eq
    apply ns
    apply symmetric_iff_entries.mpr
    intro a b
    rw [outer, eq]
    simp [Matrix.vecMulVec, mul_assoc, mul_comm]
  obtain ⟨O, r, hr, vr, orth, hand, uy, ux⟩ := field_frame_of_line v u vn out
  let U := O.transpose.mulVec u
  let w := O.transpose.mulVec p.b
  have Z (a : Fin 3) : dotProduct v (O.col a) = r * (if a = 2 then 1 else 0) := by
    rw [vr, smul_dotProduct, smul_eq_mul]
    have z : dotProduct (O.col 2) (O.col a) = (1 : Matrix (Fin 3) (Fin 3) ℝ) 2 a :=
      congrArg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 a) orth
    rw [z]
    simp [Matrix.one_apply, eq_comm]
  let A := O.transpose * p.J * O
  have entry (a b : Fin 3) : A a b = U a * (r * (if b = 2 then 1 else 0)) := by
    change (O.transpose * p.J * O) a b = _
    rw [outer, Matrix.mul_vecMulVec, Matrix.vecMulVec_mul]
    change U a * dotProduct v (O.col b) = _
    rw [Z]
  have positive : 0 < U 0 := ux
  have uy' : U 1 = 0 := uy
  have plane : w 0 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra! h
    obtain ⟨hx,hz⟩ := h
    have zeroA : A.mulVec w = 0 := by
      ext a; simp [Matrix.mulVec, dotProduct, entry, hz]
    have zeroT : A.transpose.mulVec w = 0 := by
      ext a; simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.transpose_apply, entry, hx, hz, uy']
    have trans : A.transpose = O.transpose * p.J.transpose * O := by simp [A, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [trans] at zeroT
    exact field.elim (fun h => h (pull_kernel _ _ _ orth zeroA)) (fun h => h (pull_kernel _ _ _ orth zeroT))
  let a := Real.sqrt (U 0 ^ 2 + U 2 ^ 2)
  have ha : 0 < a := Real.sqrt_pos.mpr (by positivity)
  have sq : a ^ 2 = U 0 ^ 2 + U 2 ^ 2 := Real.sq_sqrt (by positivity)
  let c := U 2 / a
  let d := U 0 / a
  let scale := r * a
  have hd : 0 < d := div_pos positive ha
  have hs : 0 < scale := mul_pos hr ha
  let s := w 0 / (scale * d)
  let t := w 2 / scale - s * c
  let g := -(w 1 / scale)
  have x : scale * (s * d) = w 0 := by dsimp [s]; field_simp
  have z : scale * (s * c + t) = w 2 := by dsimp [t]; field_simp; ring
  refine ⟨O,c,d,s,t,g,scale,orth,hand,?_,hd,hs,?_,?_⟩
  · dsimp [c,d]; field_simp; nlinarith [sq]
  · by_contra! h
    obtain ⟨sz,tz⟩ := h
    simp [sz,tz] at x z
    exact plane.elim (fun h => h x.symm) (fun h => h z.symm)
  · unfold coordinates scaled
    congr 1
    · change A = scale • (canonical c d s t g).J
      ext i j; rw [entry]
      fin_cases i <;> fin_cases j <;> simp [canonical, c, d, scale, uy']
      all_goals field_simp
    · change w = scale • (canonical c d s t g).b
      funext i; fin_cases i
      · exact x.symm
      · change w 1 = scale * -g
        dsimp [g]; field_simp
      · exact z.symm

end Lean4QIntegrability.SpinHalfNearestNeighbor.RankOnePeriodic
