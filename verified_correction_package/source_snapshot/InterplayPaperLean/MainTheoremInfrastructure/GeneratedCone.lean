import InterplayPaperLean.MonotonicityContractivity.Cones
import Mathlib.Analysis.Convex.Cone.Closure

/-! # Closed conic hulls

The cone constructions in the paper are finitely generated.  For the
monotonicity-to-contractivity interface it is convenient to package the
closure of their conic hull as a `ClosedConvexCone`.
-/

namespace InterplayPaperLean

noncomputable section

def closedConicHull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (s : Set V) (hzero : (0 : V) ∈ s) : ClosedConvexCone V where
  toConvexCone := (ConvexCone.hull ℝ s).closure
  zero_mem := subset_closure (ConvexCone.subset_hull hzero)
  isClosed := isClosed_closure

theorem subset_closedConicHull {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {s : Set V} {hzero : (0 : V) ∈ s} : s ⊆ closedConicHull s hzero :=
  ConvexCone.subset_hull.trans subset_closure

end

end InterplayPaperLean
