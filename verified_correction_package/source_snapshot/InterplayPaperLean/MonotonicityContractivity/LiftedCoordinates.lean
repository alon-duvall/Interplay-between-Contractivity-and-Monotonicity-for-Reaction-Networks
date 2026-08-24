import InterplayPaperLean.MainTheoremStatement.WeakContractivity
import Mathlib.Data.Fin.Tuple.Basic

/-! # Coordinates for the one-dimensional lift

The paper appends a constant dummy coordinate.  We place it first, which is
definitionally convenient with `Fin.cons`.
-/

namespace InterplayPaperLean

noncomputable section

def horizontalLift {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons 0 x

def affineLift {n : ℕ} (x : Fin n → ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons 1 x

def liftTail {n : ℕ} (z : Fin (n + 1) → ℝ) : Fin n → ℝ :=
  fun i => z i.succ

@[simp] theorem horizontalLift_zero {n : ℕ} :
    horizontalLift (0 : Fin n → ℝ) = 0 := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [horizontalLift]

@[simp] theorem liftTail_horizontalLift {n : ℕ} (x : Fin n → ℝ) :
    liftTail (horizontalLift x) = x := by
  funext i
  simp [liftTail, horizontalLift]

@[simp] theorem liftTail_affineLift {n : ℕ} (x : Fin n → ℝ) :
    liftTail (affineLift x) = x := by
  funext i
  simp [liftTail, affineLift]

theorem horizontalLift_injective {n : ℕ} :
    Function.Injective (horizontalLift : (Fin n → ℝ) → Fin (n + 1) → ℝ) := by
  intro x y h
  simpa only [liftTail_horizontalLift] using congrArg liftTail h

def horizontalLiftLinear (n : ℕ) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (n + 1) → ℝ) where
  toFun := horizontalLift
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [horizontalLift]
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i <;> simp [horizontalLift]

@[simp] theorem horizontalLiftLinear_apply {n : ℕ} (x : Fin n → ℝ) :
    horizontalLiftLinear n x = horizontalLift x := rfl

/-- Pull a norm on the lifted space back to the original coordinates. -/
def PaperNorm.pullbackHorizontal {n : ℕ}
    (norm : PaperNorm (Fin (n + 1) → ℝ)) : PaperNorm (Fin n → ℝ) where
  toSeminorm := norm.toSeminorm.comp (horizontalLiftLinear n)
  definite := by
    intro v hv
    have hlift : horizontalLift v = 0 := norm.definite (horizontalLift v) hv
    apply horizontalLift_injective
    simpa using hlift

@[simp] theorem PaperNorm.pullbackHorizontal_apply {n : ℕ}
    (norm : PaperNorm (Fin (n + 1) → ℝ)) (v : Fin n → ℝ) :
    norm.pullbackHorizontal v = norm (horizontalLift v) := rfl

end

end InterplayPaperLean
