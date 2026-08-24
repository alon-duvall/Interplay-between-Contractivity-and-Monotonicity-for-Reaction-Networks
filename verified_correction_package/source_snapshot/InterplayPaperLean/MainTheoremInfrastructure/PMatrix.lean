import InterplayPaperLean.MainTheoremStatement.MatrixClasses
import Mathlib.Data.Matrix.Mul

/-! # The `P` factor is injective

The paper repeatedly uses that a matrix in `𝒫` has disjoint, nonempty column
supports.  This file records the resulting injectivity explicitly.
-/

namespace InterplayPaperLean

open Matrix

noncomputable section

theorem inP_row_unique {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : InP P) {i : Fin m} {j k : Fin n}
    (hij : P i j ≠ 0) (hik : P i k ≠ 0) : j = k := by
  apply (Finset.card_le_one_iff.mp (hP.1 i))
  · simp [hij]
  · simp [hik]

theorem inP_mulVec_apply {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : InP P) {i : Fin m} {j : Fin n} (hij : P i j ≠ 0)
    (v : Fin n → ℝ) : P.mulVec v i = P i j * v j := by
  rw [Matrix.mulVec, dotProduct]
  exact Finset.sum_eq_single j (fun k _ hkj => by
    have hik : P i k = 0 := by
      by_contra hik
      exact hkj (inP_row_unique hP hik hij)
    simp [hik]) (by simp)

theorem inP_mul_apply {m n l : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : InP P) {i : Fin m} {j : Fin n} (hij : P i j ≠ 0)
    (A : Matrix (Fin n) (Fin l) ℝ) (r : Fin l) :
    (P * A) i r = P i j * A j r := by
  rw [Matrix.mul_apply]
  exact Finset.sum_eq_single j (fun k _ hkj => by
    have hik : P i k = 0 := by
      by_contra hik
      exact hkj (inP_row_unique hP hik hij)
    simp [hik]) (by simp)

theorem inP_preserves_column_sign_product {m n l : ℕ}
    {P : Matrix (Fin m) (Fin n) ℝ} (hP : InP P)
    (A : Matrix (Fin n) (Fin l) ℝ) (v : Fin n → ℝ) (r : Fin l)
    (h : ∀ j, 0 ≤ v j * A j r) (i : Fin m) :
    0 ≤ P.mulVec v i * (P * A) i r := by
  classical
  by_cases hex : ∃ j, P i j ≠ 0
  · obtain ⟨j, hij⟩ := hex
    rw [inP_mulVec_apply hP hij, inP_mul_apply hP hij]
    rw [show P i j * v j * (P i j * A j r) =
      (P i j) ^ 2 * (v j * A j r) by ring]
    exact mul_nonneg (sq_nonneg _) (h j)
  · have hz : ∀ j, P i j = 0 := fun j => not_ne_iff.mp (not_exists.mp hex j)
    have hmv : P.mulVec v i = 0 := by simp [Matrix.mulVec, dotProduct, hz]
    have hmA : (P * A) i r = 0 := by simp [Matrix.mul_apply, hz]
    rw [hmv, hmA]
    simp

theorem inP_mulVec_injective {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : InP P) : Function.Injective P.mulVec := by
  intro v w hvw
  funext j
  obtain ⟨i, hij⟩ := hP.2 j
  have hi := congrFun hvw i
  rw [inP_mulVec_apply hP hij, inP_mulVec_apply hP hij] at hi
  exact (mul_left_cancel₀ hij hi)

theorem inP_mulVec_eq_zero_iff {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : InP P) (v : Fin n → ℝ) : P.mulVec v = 0 ↔ v = 0 := by
  constructor
  · intro hv
    exact inP_mulVec_injective hP (by simpa using hv)
  · rintro rfl
    simp

end

end InterplayPaperLean
