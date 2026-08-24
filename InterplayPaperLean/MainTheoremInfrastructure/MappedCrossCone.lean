import InterplayPaperLean.MainTheoremInfrastructure.ExplicitCrossCone
import InterplayPaperLean.MainTheoremInfrastructure.PMatrix
import InterplayPaperLean.ReactionNetworks.Stoichiometry
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-! Transport of the explicit cross-polytope cone through a `P` matrix. -/

namespace InterplayPaperLean

noncomputable section

def liftedPLinear {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ) :
    (Fin (n + 1) → ℝ) →ₗ[ℝ] (Fin (m + 1) → ℝ) where
  toFun z := Fin.cons (z 0) (P.mulVec (liftTail z))
  map_add' x y := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have ht : liftTail (x + y) = liftTail x + liftTail y := by
        funext k
        rfl
      rw [ht, Matrix.mulVec_add]
      rfl
  map_smul' c x := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · have ht : liftTail (c • x) = c • liftTail x := by
        funext k
        rfl
      rw [ht, Matrix.mulVec_smul]
      rfl

@[simp] theorem liftedPLinear_affineLift {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    liftedPLinear P (affineLift v) = affineLift (P.mulVec v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftedPLinear, affineLift]
  · change P.mulVec (liftTail (affineLift v)) j = P.mulVec v j
    rw [liftTail_affineLift]

@[simp] theorem liftedPLinear_horizontalLift {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    liftedPLinear P (horizontalLift v) = horizontalLift (P.mulVec v) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftedPLinear, horizontalLift]
  · change P.mulVec (liftTail (horizontalLift v)) j = P.mulVec v j
    rw [liftTail_horizontalLift]

theorem liftedPLinear_injective {m n : ℕ} {P : Matrix (Fin m) (Fin n) ℝ}
    (hP : InP P) : Function.Injective (liftedPLinear P) := by
  intro x y hxy
  have hhead : x 0 = y 0 := congrFun hxy 0
  have htailP : P.mulVec (liftTail x) = P.mulVec (liftTail y) := by
    funext j
    exact congrFun hxy j.succ
  have htail : liftTail x = liftTail y := inP_mulVec_injective hP htailP
  funext i
  refine Fin.cases hhead (fun j => congrFun htail j) i

def mappedExplicitCrossCone {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) (hP : InP P) :
    ClosedConvexCone (Fin (m + 1) → ℝ) where
  toConvexCone := (explicitCrossCone n).toConvexCone.map (liftedPLinear P)
  zero_mem := ⟨0, (explicitCrossCone n).zero_mem, by simp⟩
  isClosed := by
    rw [ConvexCone.coe_map]
    exact (LinearMap.isClosedEmbedding_of_injective
      (LinearMap.ker_eq_bot.mpr (liftedPLinear_injective hP))).isClosed_iff_image_isClosed.mp
      (explicitCrossCone n).isClosed

def liftedPRangeEquiv {m n : ℕ} (P : Matrix (Fin m) (Fin n) ℝ)
    (hP : InP P) :
    (Fin (n + 1) → ℝ) ≃L[ℝ] LinearMap.range (liftedPLinear P) :=
  (LinearEquiv.ofInjective (liftedPLinear P) (liftedPLinear_injective hP)).toContinuousLinearEquiv

def rangeInclusionIsometry {V W : Type*}
    [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    (f : V →ₗ[ℝ] W) : LinearMap.range f →ₗᵢ[ℝ] W where
  toLinearMap := (LinearMap.range f).subtype
  norm_map' _ := rfl

theorem mappedExplicitCrossCone_strictlyPositive {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) (hP : InP P) :
    (mappedExplicitCrossCone P hP).StrictlyPositive
      (affineLift (P.mulVec (0 : Fin n → ℝ))) := by
  let e := liftedPRangeEquiv P hP
  let ι := rangeInclusionIsometry (liftedPLinear P)
  have hb : affineLift (0 : Fin n → ℝ) ∈
      intrinsicInterior ℝ (explicitCrossCone n : Set (Fin (n + 1) → ℝ)) :=
    affineLift_zero_strictlyPositive n
  have he : e (affineLift (0 : Fin n → ℝ)) ∈
      intrinsicInterior ℝ (e '' (explicitCrossCone n : Set (Fin (n + 1) → ℝ))) := by
    change e.toContinuousAffineEquiv (affineLift (0 : Fin n → ℝ)) ∈
      intrinsicInterior ℝ
        (e.toContinuousAffineEquiv '' (explicitCrossCone n : Set (Fin (n + 1) → ℝ)))
    rw [e.toContinuousAffineEquiv.intrinsicInterior_image]
    exact ⟨_, hb, rfl⟩
  have hi : ι (e (affineLift (0 : Fin n → ℝ))) ∈
      intrinsicInterior ℝ
        (ι '' (e '' (explicitCrossCone n : Set (Fin (n + 1) → ℝ)))) := by
    change ι.toAffineIsometry (e (affineLift (0 : Fin n → ℝ))) ∈
      intrinsicInterior ℝ
        (ι.toAffineIsometry '' (e '' (explicitCrossCone n : Set (Fin (n + 1) → ℝ))))
    rw [ι.toAffineIsometry.intrinsicInterior_image]
    exact ⟨_, he, rfl⟩
  have hset : ι '' (e '' (explicitCrossCone n : Set (Fin (n + 1) → ℝ))) =
      (mappedExplicitCrossCone P hP : Set (Fin (m + 1) → ℝ)) := by
    ext z
    constructor
    · rintro ⟨q, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨x, hx, rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨e x, ⟨x, hx, rfl⟩, rfl⟩
  have hval : ι (e (affineLift (0 : Fin n → ℝ))) =
      affineLift (P.mulVec (0 : Fin n → ℝ)) := by
    change liftedPLinear P (affineLift (0 : Fin n → ℝ)) = _
    rw [liftedPLinear_affineLift]
  change affineLift (P.mulVec (0 : Fin n → ℝ)) ∈
    intrinsicInterior ℝ (mappedExplicitCrossCone P hP : Set (Fin (m + 1) → ℝ))
  rw [← hset, ← hval]
  exact hi

def mappedHorizontalSubspace {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) : Submodule ℝ (Fin (m + 1) → ℝ) :=
  (⊤ : Submodule ℝ (Fin n → ℝ)).map
    ((liftedPLinear P).comp (horizontalLiftLinear n))

theorem mappedHorizontalSubspace_element {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) (v : Fin n → ℝ) :
    horizontalLift (P.mulVec v) ∈ mappedHorizontalSubspace P := by
  refine ⟨v, Submodule.mem_top, ?_⟩
  simp [mappedHorizontalSubspace]

theorem mappedExplicitCrossCone_pointedAlong {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) (hP : InP P) :
    (mappedExplicitCrossCone P hP).PointedAlong (mappedHorizontalSubspace P) := by
  ext z
  constructor
  · rintro ⟨hzK, hzS⟩
    rcases hzK with ⟨x, hxK, rfl⟩
    rcases hzS with ⟨v, -, hv⟩
    have heq : x = horizontalLift v := by
      apply liftedPLinear_injective hP
      simpa [mappedHorizontalSubspace] using hv.symm
    subst x
    have hv0 := horizontal_explicitCrossCone_only_zero hxK
    simp [hv0]
  · intro hz
    have hz0 : z = 0 := by simpa using hz
    subst z
    exact ⟨(mappedExplicitCrossCone P hP).zero_mem, Submodule.zero_mem _⟩

theorem mappedHorizontalSubspace_le_span {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) (hP : InP P) :
    mappedHorizontalSubspace P ≤ (mappedExplicitCrossCone P hP).span := by
  rintro z ⟨v, -, rfl⟩
  have hv := horizontalLift_mem_explicitCrossCone_span v
  have hmap : Submodule.map (liftedPLinear P) (explicitCrossCone n).span ≤
      (mappedExplicitCrossCone P hP).span := by
    rw [ClosedConvexCone.span, Submodule.map_span]
    apply Submodule.span_mono
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x, hx, rfl⟩
  exact hmap ⟨horizontalLift v, hv, rfl⟩

theorem horizontalStoichiometricSubspace_le_mappedHorizontal
    {species intermediate reactions : ℕ}
    (network : ReactionNetwork species reactions)
    (P : Matrix (Fin species) (Fin intermediate) ℝ)
    (A : Matrix (Fin intermediate) (Fin reactions) ℝ)
    (hfactor : network.stoichiometricMatrix = P * A) :
    network.StoichiometricSubspace.map (horizontalLiftLinear species) ≤
      mappedHorizontalSubspace P := by
  rintro _ ⟨u, hu, rfl⟩
  rcases hu with ⟨c, hc⟩
  rw [Matrix.mulVecLin_apply] at hc
  have huP : u = P.mulVec (A.mulVec c) := by
    calc
      u = network.stoichiometricMatrix.mulVec c := hc.symm
      _ = (P * A).mulVec c := by rw [hfactor]
      _ = P.mulVec (A.mulVec c) := (Matrix.mulVec_mulVec c P A).symm
  rw [huP]
  exact mappedHorizontalSubspace_element P (A.mulVec c)

theorem mappedExplicitCrossCone_stoichiometricGeometry
    {species intermediate reactions : ℕ}
    (network : ReactionNetwork species reactions)
    (P : Matrix (Fin species) (Fin intermediate) ℝ) (hP : InP P)
    (A : Matrix (Fin intermediate) (Fin reactions) ℝ)
    (hfactor : network.stoichiometricMatrix = P * A) :
    let S := network.StoichiometricSubspace.map (horizontalLiftLinear species)
    S ≤ (mappedExplicitCrossCone P hP).span ∧
      (mappedExplicitCrossCone P hP).PointedAlong S := by
  dsimp
  have hsub := horizontalStoichiometricSubspace_le_mappedHorizontal
    network P A hfactor
  exact ⟨hsub.trans (mappedHorizontalSubspace_le_span P hP),
    (mappedExplicitCrossCone_pointedAlong P hP).mono hsub⟩

end

end InterplayPaperLean
