module

public import Lean4QIntegrability.Core.Spin.Pauli

@[expose] public section

namespace Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane

/-- Embed a planar exchange table in the X, Y, Z table. -/
def padPlane (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![B 0 0, B 0 1, 0; B 1 0, B 1 1, 0; 0, 0, 0]

/-- Entry (a,b) is the coefficient of the selected output letter in
[σᵃ,σᵇ]/(2i), in X,Y,Z order. -/
def crossTable : Pauli → Matrix (Fin 3) (Fin 3) ℂ
  | .I => 0
  | .X => !![0,0,0; 0,0,1; 0,-1,0]
  | .Y => !![0,0,-1; 0,0,0; 1,0,0]
  | .Z => !![0,1,0; -1,0,0; 0,0,0]

private theorem pad_mul (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    padPlane (A * B) = padPlane A * padPlane B := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [padPlane, Matrix.mul_apply, Fin.sum_univ_three,
    Fin.sum_univ_two]

/-- A left extension with vanishing last Z column forces that column of the
source table to vanish. X and Z output rows suffice. -/
theorem last_z_eq_zero (B D : Matrix (Fin 2) (Fin 2) ℂ) (hDB : D * B = 1)
    (T : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ p i, (padPlane B * crossTable p * T) i 2 = 0) : ∀ i, T i 2 = 0 := by
  have reduced (p) (i : Fin 3) : (padPlane 1 * crossTable p * T) i 2 = 0 := by
    calc
      _ = (padPlane D * (padPlane B * crossTable p * T)) i 2 := by
        rw [← hDB, pad_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by simp [Matrix.mul_apply, h p]
  intro i
  fin_cases i
  · simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using reduced .Z 1
  · simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using reduced .Z 0
  · simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using reduced .X 1

/-- The right extension gives the corresponding conclusion for the first Z row. -/
theorem first_z_eq_zero (B D : Matrix (Fin 2) (Fin 2) ℂ) (hBD : B * D = 1)
    (T : Matrix (Fin 3) (Fin 3) ℂ)
    (h : ∀ p j, (T * crossTable p * padPlane B) 2 j = 0) : ∀ j, T 2 j = 0 := by
  have reduced (p) (j : Fin 3) : (T * crossTable p * padPlane 1) 2 j = 0 := by
    calc
      _ = ((T * crossTable p * padPlane B) * padPlane D) 2 j := by
        rw [← hBD, pad_mul]; simp only [Matrix.mul_assoc]
      _ = 0 := by simp [Matrix.mul_apply, h p]
  intro j
  fin_cases j
  · simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using reduced .Z 1
  · simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using reduced .Z 0
  · simpa [padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three] using reduced .X 1

/-- The right-boundary highest-range row for an arbitrary ordered interior.
Appending Z extends the window at the right. A Z at its left end admits the
second extension from the next site. Invertibility of R eliminates all
interiors containing I, X or Y. Site coefficients need not be uniform. -/
theorem interior_eq_zero {Site : Type*} (next : Site → Site) (n : ℕ)
    (C : Site → List Pauli → Matrix (Fin 2) (Fin 2) ℂ) (L R Rinv : Matrix (Fin 2) (Fin 2) ℂ)
    (hR : R * Rinv = 1)
    (row : ∀ j p (m : List Pauli), m.length = n →
      C j (p :: m) * R = if p = .Z then L * C (next j) (m ++ [.Z]) else 0)
    (j : Site) (pre : List Pauli) (a : Pauli) (tail : List Pauli)
    (ha : a ≠ .Z) (hsize : (pre ++ a :: tail).length = n + 1) :
    C j (pre ++ a :: tail) = 0 := by
  have recover (T : Matrix (Fin 2) (Fin 2) ℂ) (hT : T * R = 0) : T = 0 := by
    simpa [Matrix.mul_assoc, hR] using congrArg (· * Rinv) hT
  induction pre generalizing j tail with
  | nil =>
    apply recover
    simpa [ha] using row j a tail (by simpa using hsize)
  | cons p pre ih =>
    change C j (p :: (pre ++ a :: tail)) = 0
    apply recover
    rw [row j p (pre ++ a :: tail) (by simpa using hsize)]
    split
    · have h := ih (next j) (tail ++ [.Z]) (by simp at hsize ⊢; omega)
      simpa [List.append_assoc] using congrArg (L * ·) h
    · rfl

/-- Planar corner of a tensor of traceless endpoint coefficients. -/
def corner (T : Matrix (Fin 3) (Fin 3) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![T 0 0, T 0 1; T 1 0, T 1 1]

private theorem pad_corner (T : Matrix (Fin 3) (Fin 3) ℂ)
    (row : ∀ i, T 2 i = 0) (col : ∀ i, T i 2 = 0) : padPlane (corner T) = T := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [corner, padPlane, row, col]

private theorem sandwich (A B : Matrix (Fin 2) (Fin 2) ℂ) (p : Pauli) :
    corner (padPlane A * crossTable p * padPlane B) =
    if p = .Z then A * !![0,1; -1,0] * B else 0 := by
  cases p <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [corner, padPlane, crossTable, Matrix.mul_apply, Fin.sum_univ_three, Fin.sum_univ_two]

/-- Highest-range bond-extension rows imply planar endpoints and a Z-only
interior. The rows compare the extensions from two successive sites. -/
theorem shape_of_extension_rows {Site : Type*} (next : Site → Site) (onto : Function.Surjective next)
    (n : ℕ) (T : Site → List Pauli → Matrix (Fin 3) (Fin 3) ℂ)
    (B D : Matrix (Fin 2) (Fin 2) ℂ) (hDB : D * B = 1) (hBD : B * D = 1)
    (raw : ∀ j p q (m : List Pauli), m.length = n →
      padPlane B * crossTable p * T (next j) (m ++ [q]) =
      T j (p :: m) * crossTable q * padPlane B) :
    (∀ j w, w.length = n + 1 → padPlane (corner (T j w)) = T j w) ∧
    (∀ j pre a tail, a ≠ .Z → (pre ++ a :: tail).length = n + 1 →
      T j (pre ++ a :: tail) = 0) := by
  have endpoints (j : Site) (w : List Pauli) (hw : w.length = n+1) :
      padPlane (corner (T j w)) = T j w := by
    apply pad_corner
    · cases w with
      | nil => simp at hw
      | cons p m =>
        apply first_z_eq_zero B D hBD
        intro q i
        rw [← raw j p q m (by simpa using hw), Matrix.mul_assoc]
        simp [Matrix.mul_apply, padPlane, Fin.sum_univ_three]
    · obtain ⟨i,rfl⟩ := onto j
      have split (v : List Pauli) (hne : v ≠ []) : ∃ m q, v = m ++ [q] := by
        induction v with
        | nil => exact (hne rfl).elim
        | cons a r ih =>
          by_cases h : r = []
          · exact ⟨[], a, by simp [h]⟩
          · obtain ⟨m, q, he⟩ := ih h
            exact ⟨a :: m, q, by simp [he]⟩
      obtain ⟨m, q, rfl⟩ := split w (by intro h; simp [h] at hw)
      apply last_z_eq_zero B D hDB
      intro p i'
      rw [raw i p q m (by simpa using hw)]
      simp [Matrix.mul_apply, padPlane, Fin.sum_univ_three]
  refine ⟨endpoints, ?_⟩
  let E : Matrix (Fin 2) (Fin 2) ℂ := !![0,1; -1,0]
  have hE : E * -E = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> norm_num [E, Matrix.mul_apply, Fin.sum_univ_two]
  have row (j : Site) (p : Pauli) (m : List Pauli) (hm : m.length = n) :
      corner (T j (p :: m)) * (E * B) =
      if p = .Z then (B * E) * corner (T (next j) (m ++ [.Z])) else 0 := by
    have e := congrArg corner (raw j p .Z m hm).symm
    rw [← endpoints j (p :: m) (by simp [hm]),
      ← endpoints (next j) (m ++ [Pauli.Z]) (by simp [hm])] at e
    rw [sandwich, sandwich] at e
    simpa only [ite_true, E, Matrix.mul_assoc] using e
  intro j pre a tail ha hw
  have vanish := interior_eq_zero next n (fun i w => corner (T i w)) (B * E) (E * B)
    (D * -E) (by rw [Matrix.mul_assoc, ← Matrix.mul_assoc B, hBD, one_mul, hE]) row
    j pre a tail ha hw
  rw [← endpoints _ _ hw, vanish]
  ext i l
  fin_cases i <;> fin_cases l <;> rfl

end Lean4QIntegrability.Results.SpinHalfNearestNeighbor.NoHigherLocalCharges.PlanarInPlane
