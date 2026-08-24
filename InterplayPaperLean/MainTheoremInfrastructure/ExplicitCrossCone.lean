import InterplayPaperLean.MonotonicityContractivity.LiftedCoordinates
import InterplayPaperLean.MonotonicityContractivity.Cones
import Mathlib.Topology.Algebra.Order.Floor

/-! An explicit model of the cone over the cross-polytope. -/

namespace InterplayPaperLean

open Set

noncomputable section

def tailL1 {n : ℕ} (z : Fin (n + 1) → ℝ) : ℝ :=
  ∑ i : Fin n, |liftTail z i|

def explicitCrossConeSet (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {z | tailL1 z ≤ z 0}

theorem explicitCrossConeSet_zero_mem (n : ℕ) :
    (0 : Fin (n + 1) → ℝ) ∈ explicitCrossConeSet n := by
  simp [explicitCrossConeSet, tailL1, liftTail]

theorem explicitCrossConeSet_add_mem {n : ℕ} {x y : Fin (n + 1) → ℝ}
    (hx : x ∈ explicitCrossConeSet n) (hy : y ∈ explicitCrossConeSet n) :
    x + y ∈ explicitCrossConeSet n := by
  rw [explicitCrossConeSet] at hx hy ⊢
  calc
    tailL1 (x + y) ≤ tailL1 x + tailL1 y := by
      unfold tailL1
      rw [← Finset.sum_add_distrib]
      apply Finset.sum_le_sum
      intro i _hi
      simpa [liftTail] using abs_add_le (x i.succ) (y i.succ)
    _ ≤ x 0 + y 0 := add_le_add hx hy
    _ = (x + y) 0 := rfl

theorem explicitCrossConeSet_smul_mem {n : ℕ} {c : ℝ}
    (hc : 0 < c) {x : Fin (n + 1) → ℝ}
    (hx : x ∈ explicitCrossConeSet n) :
    c • x ∈ explicitCrossConeSet n := by
  rw [explicitCrossConeSet] at hx ⊢
  have hc0 : 0 ≤ c := hc.le
  calc
    tailL1 (c • x) = c * tailL1 x := by
      simp [tailL1, liftTail, abs_mul, abs_of_nonneg hc0,
        Finset.mul_sum]
    _ ≤ c * x 0 := mul_le_mul_of_nonneg_left hx hc0
    _ = (c • x) 0 := rfl

def explicitCrossCone (n : ℕ) : ClosedConvexCone (Fin (n + 1) → ℝ) where
  toConvexCone := {
    carrier := explicitCrossConeSet n
    smul_mem' := @explicitCrossConeSet_smul_mem n
    add_mem' := fun {x} hx {y} hy =>
      @explicitCrossConeSet_add_mem n x y hx hy }
  zero_mem := explicitCrossConeSet_zero_mem n
  isClosed := by
    change IsClosed {z : Fin (n + 1) → ℝ |
      (∑ i : Fin n, |z i.succ|) ≤ z 0}
    exact isClosed_le (by fun_prop) (by fun_prop)

@[simp] theorem mem_explicitCrossCone {n : ℕ} {z : Fin (n + 1) → ℝ} :
    z ∈ explicitCrossCone n ↔ tailL1 z ≤ z 0 := Iff.rfl

theorem horizontal_explicitCrossCone_only_zero {n : ℕ} {v : Fin n → ℝ}
    (hv : horizontalLift v ∈ explicitCrossCone n) : v = 0 := by
  have hsum : (∑ i : Fin n, |v i|) ≤ 0 := by
    have hv' : tailL1 (horizontalLift v) ≤ horizontalLift v 0 := hv
    change (∑ i : Fin n, |v i|) ≤ 0 at hv'
    exact hv'
  funext i
  have hi : |v i| ≤ 0 := by
    exact le_trans
      (Finset.single_le_sum (s := Finset.univ)
        (fun j _ => abs_nonneg (v j)) (Finset.mem_univ i)) hsum
  exact abs_eq_zero.mp (le_antisymm hi (abs_nonneg _))

theorem explicitCrossCone_pointedAlongHorizontal (n : ℕ) :
    (explicitCrossCone n).PointedAlong
      ((⊤ : Submodule ℝ (Fin n → ℝ)).map (horizontalLiftLinear n)) := by
  ext z
  constructor
  · rintro ⟨hzK, hzS⟩
    rcases hzS with ⟨v, -, rfl⟩
    have hv := horizontal_explicitCrossCone_only_zero hzK
    simp [hv]
  · intro hz
    have : z = 0 := by simpa using hz
    subst z
    exact ⟨(explicitCrossCone n).zero_mem, Submodule.zero_mem _⟩

theorem affineLift_zero_strictlyPositive (n : ℕ) :
    (explicitCrossCone n).StrictlyPositive (affineLift (0 : Fin n → ℝ)) := by
  apply interior_subset_intrinsicInterior
  let U : Set (Fin (n + 1) → ℝ) :=
    {z | (∑ i : Fin n, |z i.succ|) < z 0}
  have hUopen : IsOpen U := by
    exact isOpen_lt (by fun_prop) (by fun_prop)
  have hbU : affineLift (0 : Fin n → ℝ) ∈ U := by
    simp [U, affineLift]
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (hUopen.mem_nhds hbU) ?_
  intro z hz
  change tailL1 z ≤ z 0
  change (∑ i : Fin n, |z i.succ|) < z 0 at hz
  simpa [tailL1, liftTail] using le_of_lt hz

theorem horizontalLift_mem_explicitCrossCone_span {n : ℕ} (v : Fin n → ℝ) :
    horizontalLift v ∈ (explicitCrossCone n).span := by
  let L : ℝ := ∑ i : Fin n, |v i|
  let z : Fin (n + 1) → ℝ := Fin.cons L v
  let w : Fin (n + 1) → ℝ := Fin.cons L 0
  have hz : z ∈ explicitCrossCone n := by
    change tailL1 z ≤ z 0
    change L ≤ L
    exact le_rfl
  have hw : w ∈ explicitCrossCone n := by
    change tailL1 w ≤ w 0
    dsimp [w]
    simp only [tailL1, liftTail, Fin.cons_succ, Pi.zero_apply, abs_zero,
      Finset.sum_const_zero, Fin.cons_zero]
    exact Finset.sum_nonneg fun i _ => abs_nonneg (v i)
  have hsub : z - w ∈ (explicitCrossCone n).span :=
    Submodule.sub_mem _ (Submodule.subset_span hz) (Submodule.subset_span hw)
  have heq : z - w = horizontalLift v := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [z, w, horizontalLift]
    · simp [z, w, horizontalLift]
  rwa [heq] at hsub

theorem horizontalSubspace_le_explicitCrossCone_span (n : ℕ) :
    ((⊤ : Submodule ℝ (Fin n → ℝ)).map (horizontalLiftLinear n)) ≤
      (explicitCrossCone n).span := by
  rintro z ⟨v, -, rfl⟩
  exact horizontalLift_mem_explicitCrossCone_span v

end

end InterplayPaperLean
