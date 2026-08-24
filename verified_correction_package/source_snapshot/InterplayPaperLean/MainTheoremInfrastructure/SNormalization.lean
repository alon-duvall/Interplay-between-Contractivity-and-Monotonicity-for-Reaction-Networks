import InterplayPaperLean.MainTheoremInfrastructure.PositiveDiagonalScaling
import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Ring.Nat

/-! # Normalizing matrices in `S`

A one-entry column of an `S` matrix is doubled, while a two-entry column is
left unchanged.  The inverse positive scaling is absorbed into `D`.  Thus all
nonzero normalized columns have `ℓ¹` weight two, exactly as required by the
cross-polytope construction in the paper.
-/

namespace InterplayPaperLean

open Matrix

noncomputable section

def columnSupport {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    Finset (Fin m) :=
  Finset.univ.filter fun i => A i j ≠ 0

def sColumnScale {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  if (columnSupport A j).card = 1 then 2 else 1

def normalizeS {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin m) (Fin n) ℝ :=
  fun i j => sColumnScale A j * A i j

def normalizationDiagonal {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal fun j => (sColumnScale A j)⁻¹

theorem sColumnScale_eq_one_or_two {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    sColumnScale A j = 1 ∨ sColumnScale A j = 2 := by
  simp only [sColumnScale]
  split <;> simp_all

theorem sColumnScale_pos {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) :
    0 < sColumnScale A j := by
  rcases sColumnScale_eq_one_or_two A j with h | h <;> simp [h]

theorem normalizationDiagonal_inD {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) : InD (normalizationDiagonal A) := by
  constructor
  · intro i j hij
    simp [normalizationDiagonal, hij]
  · intro i
    simp only [normalizationDiagonal, Matrix.diagonal_apply_eq]
    exact inv_pos.mpr (sColumnScale_pos A i)

theorem normalizeS_mul_normalizationDiagonal {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) :
    normalizeS A * normalizationDiagonal A = A := by
  ext i j
  rw [normalizationDiagonal, Matrix.mul_diagonal]
  simp only [normalizeS, Matrix.diagonal_apply_eq]
  calc
    (sColumnScale A j * A i j) * (sColumnScale A j)⁻¹ =
        A i j * (sColumnScale A j * (sColumnScale A j)⁻¹) := by ring
    _ = A i j := by simp [ne_of_gt (sColumnScale_pos A j)]

def absorbNormalization {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (D : Matrix (Fin n) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  normalizationDiagonal A * D

theorem absorbNormalization_inD {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    {D : Matrix (Fin n) (Fin n) ℝ} (hD : InD D) :
    InD (absorbNormalization A D) := by
  rw [inD_eq_diagonal hD]
  constructor
  · intro i j hij
    simp [absorbNormalization, normalizationDiagonal, hij]
  · intro i
    simp only [absorbNormalization, normalizationDiagonal, Matrix.diagonal_mul,
      Matrix.diagonal_apply_eq]
    exact mul_pos (inv_pos.mpr (sColumnScale_pos A i)) (hD.2 i)

theorem normalizeS_absorbNormalization {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (D : Matrix (Fin n) (Fin n) ℝ) :
    normalizeS A * absorbNormalization A D = A * D := by
  simp only [absorbNormalization, ← Matrix.mul_assoc,
    normalizeS_mul_normalizationDiagonal]

theorem normalizeS_has_sign_or_double_entries {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasSignEntries A) (i j) :
    normalizeS A i j = -2 ∨ normalizeS A i j = -1 ∨
      normalizeS A i j = 0 ∨ normalizeS A i j = 1 ∨ normalizeS A i j = 2 := by
  rcases sColumnScale_eq_one_or_two A j with hs | hs <;>
    rcases hA i j with ha | ha | ha <;> simp [normalizeS, hs, ha]

theorem normalizeS_support {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (j : Fin n) : columnSupport (normalizeS A) j = columnSupport A j := by
  ext i
  simp [columnSupport, normalizeS, ne_of_gt (sColumnScale_pos A j)]

def columnWeight {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) : ℝ :=
  ∑ i, |A i j|

theorem columnWeight_eq_card_support {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasSignEntries A) (j : Fin n) :
    columnWeight A j = (columnSupport A j).card := by
  classical
  rw [columnWeight]
  calc
    ∑ i, |A i j| = ∑ i, if A i j ≠ 0 then (1 : ℝ) else 0 := by
      apply Finset.sum_congr rfl
      intro i _
      rcases hA i j with h | h | h <;> simp [h]
    _ = ∑ _i ∈ columnSupport A j, (1 : ℝ) := by
      rw [← Finset.sum_filter]
      simp [columnSupport]
    _ = (columnSupport A j).card := by simp

theorem normalizeS_columnWeight {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : HasSignEntries A) (j : Fin n) :
    columnWeight (normalizeS A) j =
      sColumnScale A j * (columnSupport A j).card := by
  classical
  rw [columnWeight]
  simp_rw [normalizeS, abs_mul, abs_of_pos (sColumnScale_pos A j), ← Finset.mul_sum]
  rw [show (∑ i, |A i j|) = columnWeight A j by rfl,
    columnWeight_eq_card_support hA]

theorem normalizeS_nonzero_column_weight_two {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : InS A) (j : Fin n)
    (hne : columnSupport A j ≠ ∅) : columnWeight (normalizeS A) j = 2 := by
  rw [normalizeS_columnWeight hA.1]
  have hle := hA.2 j
  change (columnSupport A j).card ≤ 2 at hle
  have hpos : 0 < (columnSupport A j).card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hne)
  have hcard : (columnSupport A j).card = 1 ∨ (columnSupport A j).card = 2 := by omega
  rcases hcard with hcard | hcard <;> simp [sColumnScale, hcard]

end

end InterplayPaperLean
