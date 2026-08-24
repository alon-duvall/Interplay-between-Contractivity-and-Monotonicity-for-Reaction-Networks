import InterplayPaperLean.MainTheoremCounterexample
import InterplayPaperLean.MonotonicityContractivity.Theorem36Flow

/-! # Verification manifest for `interplay_paper.tex`

Every substantive mathematical claim in the corrected paper is represented
below either by an existing declaration or by a theorem that packages those
declarations in the paper's order.
-/

namespace InterplayPaperLean

open ReactionNetwork Set

noncomputable section

/-- The existential statement made by the corrected paper's counterexample
theorem, with every structural and dynamical witness exposed. -/
def CorrectedCounterexampleClaim : Prop :=
  ∃ (network : ReactionNetwork 4 2)
    (P : Matrix (Fin 4) (Fin 4) ℝ)
    (N : Matrix (Fin 4) (Fin 2) ℝ)
    (D : Matrix (Fin 2) (Fin 2) ℝ)
    (kinetics : Kinetics 4 2) (x₀ : Fin 4 → ℝ),
      network.IsNonCatalytic ∧
      network.stoichiometricMatrix = P * N * D ∧
      InP P ∧ InN N ∧ InD D ∧
      network.IsRIGraphStronglyConnected ∧
      kinetics.IsAdmissible network ∧
      x₀ ∈ NonnegativeOrthant 4 ∧
      ¬ WeaklyContractiveOn network kinetics
          (intrinsicInterior ℝ (network.StoichiometricClass x₀))

/-- The corrected paper's counterexample theorem. -/
theorem correctedCounterexampleClaim : CorrectedCounterexampleClaim := by
  refine ⟨boundaryNetwork, boundaryP, boundaryStoich, boundaryD,
    boundaryKinetics, boundaryInitial, boundaryNetwork_nonCatalytic,
    boundary_factorization, boundaryP_inP,
    Or.inr boundaryStoich_inSTranspose, boundaryD_inD,
    boundaryNetwork_riStrong, boundaryKinetics_admissible,
    boundaryInitial_nonnegative, boundaryNetwork_not_weaklyContractiveOn⟩

/-- Equation (2) of the corrected paper: the compatibility class is exactly
the displayed half-line. -/
theorem correctedPaper_compatibilityClass_exact (x : Fin 4 → ℝ) :
    x ∈ boundaryNetwork.StoichiometricClass boundaryInitial ↔
      ∃ t ≤ (1 : ℝ), x = boundaryPoint t :=
  mem_boundary_class_iff x

/-- The relative-interior direction used in the corrected paper. -/
theorem correctedPaper_halfLine_mem_relativeInterior {t : ℝ} (ht : t < 1) :
    boundaryPoint t ∈ intrinsicInterior ℝ
      (boundaryNetwork.StoichiometricClass boundaryInitial) :=
  boundaryPoint_mem_intrinsicInterior ht

/-- Every point in the displayed relative-interior family is an equilibrium. -/
theorem correctedPaper_halfLine_equilibrium {t : ℝ} (ht : t < 1) :
    boundaryPoint t ∈ intrinsicInterior ℝ
        (boundaryNetwork.StoichiometricClass boundaryInitial) ∧
      boundaryKinetics.vectorField boundaryNetwork (boundaryPoint t) = 0 :=
  ⟨boundaryPoint_mem_intrinsicInterior ht, boundaryVectorField_point_zero t⟩

/-- Distinct parameters give distinct equilibrium states, so the displayed
family is genuinely a continuum rather than a repeated parametrization. -/
theorem correctedPaper_equilibriumFamily_injective :
    Function.Injective (fun t : Set.Iio (1 : ℝ) => boundaryPoint t) := by
  intro t u h
  apply Subtype.ext
  have hcoord := congrFun h (2 : Fin 4)
  change 1 - (t : ℝ) = 1 - (u : ℝ) at hcoord
  linarith

/-- The entire compatibility class is trapped in the coordinate face
`A = B = 0`, as stated in the paper's boundary-class remark. -/
theorem correctedPaper_class_trappedInBoundaryFace
    {x : Fin 4 → ℝ}
    (hx : x ∈ boundaryNetwork.StoichiometricClass boundaryInitial) :
    x 0 = 0 ∧ x 1 = 0 := by
  rcases (mem_boundary_class_iff x).mp hx with ⟨t, -, rfl⟩
  simp [boundaryPoint]

/-- The two specific distinct equilibria used to contradict contraction. -/
theorem correctedPaper_two_distinct_equilibria :
    boundaryInitial ≠ boundarySecond ∧
    boundaryInitial ∈ intrinsicInterior ℝ
        (boundaryNetwork.StoichiometricClass boundaryInitial) ∧
    boundarySecond ∈ intrinsicInterior ℝ
        (boundaryNetwork.StoichiometricClass boundaryInitial) ∧
    boundaryKinetics.vectorField boundaryNetwork boundaryInitial = 0 ∧
    boundaryKinetics.vectorField boundaryNetwork boundarySecond = 0 := by
  refine ⟨boundaryInitial_ne_boundarySecond,
    boundaryInitial_mem_intrinsicInterior,
    boundarySecond_mem_intrinsicInterior, ?_, ?_⟩
  · simpa only [← boundaryPoint_zero] using boundaryVectorField_point_zero 0
  · simpa only [← boundaryPoint_half] using
      boundaryVectorField_point_zero (1 / 2)

/-- Exact Lean form of the corrected paper's positive theorem. The paper's
"convex subset of an affine slice" is represented by `classDomain`; convexity
is not needed because convexity of `phaseDomain` already keeps every segment
used by the proof inside the phase domain. -/
theorem correctedPaper_strongOrderImprovement_contracts
    {species reactions : ℕ}
    (network : ReactionNetwork species reactions)
    (kinetics : Kinetics species reactions)
    (evolution : LocalEvolution network kinetics)
    (phaseDomain classDomain : Set (Fin species → ℝ))
    (hphaseOpen : IsOpen phaseDomain) (hphaseConvex : Convex ℝ phaseDomain)
    (hclassPhase : classDomain ⊆ phaseDomain)
    (S : Submodule ℝ (Fin species → ℝ))
    (hclassS : ∀ ⦃x⦄, x ∈ classDomain →
      ∀ ⦃y⦄, y ∈ classDomain → y - x ∈ S)
    (K : ClosedConvexCone (Fin species → ℝ)) (b : Fin species → ℝ)
    (hb : K.StrictlyPositive b) (hb0 : b ≠ 0) (hS : S ≤ K.span)
    (hpointed : K.PointedAlong S)
    (hstrict : ∀ τ, 0 < τ →
      StrictlyOrderImprovingMapOn (evolution.evolve τ) phaseDomain K)
    (hslices : ∀ τ, 0 < τ →
      PreservesAffineSlices (evolution.evolve τ) phaseDomain S) :
    WeaklyContractiveOn network kinetics classDomain :=
  stronglyMonotoneEvolution_weaklyContractiveOn network kinetics evolution
    phaseDomain classDomain hphaseOpen hphaseConvex hclassPhase S hclassS
    K b hb hb0 hS hpointed hstrict hslices

end

end InterplayPaperLean
