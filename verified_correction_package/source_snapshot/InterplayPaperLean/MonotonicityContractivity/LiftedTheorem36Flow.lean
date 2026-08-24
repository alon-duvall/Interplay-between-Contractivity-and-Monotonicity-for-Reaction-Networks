import InterplayPaperLean.MonotonicityContractivity.LiftedCoordinates
import InterplayPaperLean.MonotonicityContractivity.Theorem36
import InterplayPaperLean.MonotonicityContractivity.Evolution

/-! # Flow form of Theorem 3.6 using a dummy coordinate

This is the form needed by the paper's main theorem: strong monotonicity lives
in the one-dimensional lift, while contractivity is asserted in the original
species coordinates.
-/

namespace InterplayPaperLean

open Set

noncomputable section

def liftedMap {n : ℕ} (F : (Fin n → ℝ) → (Fin n → ℝ)) :
    (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) :=
  fun z => Fin.cons (z 0) (F (liftTail z))

def liftedDomain {n : ℕ} (domain : Set (Fin n → ℝ)) :
    Set (Fin (n + 1) → ℝ) :=
  {z | liftTail z ∈ domain}

def horizontalSubspace {n : ℕ} (S : Submodule ℝ (Fin n → ℝ)) :
    Submodule ℝ (Fin (n + 1) → ℝ) :=
  S.map (horizontalLiftLinear n)

theorem horizontalLift_mem_horizontalSubspace {n : ℕ}
    {S : Submodule ℝ (Fin n → ℝ)} {v : Fin n → ℝ} (hv : v ∈ S) :
    horizontalLift v ∈ horizontalSubspace S := by
  exact ⟨v, hv, rfl⟩

@[simp] theorem affineLift_sub_affineLift {n : ℕ} (x y : Fin n → ℝ) :
    affineLift x - affineLift y = horizontalLift (x - y) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> simp [affineLift, horizontalLift]

@[simp] theorem liftedMap_affineLift {n : ℕ}
    (F : (Fin n → ℝ) → (Fin n → ℝ)) (x : Fin n → ℝ) :
    liftedMap F (affineLift x) = affineLift (F x) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [liftedMap, affineLift]
  · change F (liftTail (affineLift x)) j = F x j
    rw [liftTail_affineLift]

theorem liftedEvolution_weaklyContractiveOn
    {species reactions : ℕ}
    (network : ReactionNetwork species reactions)
    (kinetics : Kinetics species reactions)
    (evolution : LocalEvolution network kinetics)
    (phaseDomain classDomain : Set (Fin species → ℝ))
    (hclassPhase : classDomain ⊆ phaseDomain)
    (S : Submodule ℝ (Fin species → ℝ))
    (hclassS : ∀ ⦃x⦄, x ∈ classDomain → ∀ ⦃y⦄, y ∈ classDomain → y - x ∈ S)
    (K : ClosedConvexCone (Fin (species + 1) → ℝ))
    (b : Fin (species + 1) → ℝ)
    (hb : K.StrictlyPositive b) (hb0 : b ≠ 0)
    (hS : horizontalSubspace S ≤ K.span)
    (hpointed : K.PointedAlong (horizontalSubspace S))
    (hliftOpen : IsOpen (liftedDomain phaseDomain))
    (hliftConvex : Convex ℝ (liftedDomain phaseDomain))
    (hstrict : ∀ τ, 0 < τ → StrictlyOrderImprovingMapOn
      (liftedMap (evolution.evolve τ)) (liftedDomain phaseDomain) K)
    (hslices : ∀ τ, 0 < τ → PreservesAffineSlices
      (liftedMap (evolution.evolve τ)) (liftedDomain phaseDomain)
      (horizontalSubspace S)) :
    WeaklyContractiveOn network kinetics classDomain := by
  let normLift := extendSubspacePaperNorm (horizontalSubspace S)
    (subspaceSectionNormOfCone K (horizontalSubspace S) b hb hS hpointed)
  let norm := normLift.pullbackHorizontal
  refine ⟨norm, ?_⟩
  intro x y hxstay hystay hinitial t₁ hxt₁ hyt₁ t₂ hxt₂ hyt₂ ht
  let Δ := t₂ - t₁
  have hΔ : 0 < Δ := sub_pos.mpr ht
  have hxphase : x.state t₁ ∈ phaseDomain := hclassPhase (hxstay t₁ hxt₁)
  have hyphase : y.state t₁ ∈ phaseDomain := hclassPhase (hystay t₁ hyt₁)
  have hxLift : affineLift (x.state t₁) ∈ liftedDomain phaseDomain := by
    simpa [liftedDomain] using hxphase
  have hyLift : affineLift (y.state t₁) ∈ liftedDomain phaseDomain := by
    simpa [liftedDomain] using hyphase
  have hdiffS : x.state t₁ - y.state t₁ ∈ S := by
    simpa only [neg_sub] using
      S.neg_mem (hclassS (hxstay t₁ hxt₁) (hystay t₁ hyt₁))
  have hdiffLift : affineLift (x.state t₁) - affineLift (y.state t₁) ∈
      horizontalSubspace S := by
    rw [affineLift_sub_affineLift]
    exact horizontalLift_mem_horizontalSubspace hdiffS
  have hdistinct : x.state t₁ ≠ y.state t₁ := by
    intro heq
    have hxExists := evolution.trajectory_exists x t₁ hxt₁
    have hyExists := evolution.trajectory_exists y t₁ hyt₁
    apply hinitial
    apply evolution.injective hxExists hyExists
    rw [evolution.trajectory_eq_evolve x hxt₁,
      evolution.trajectory_eq_evolve y hyt₁]
    exact heq
  have hdistinctLift : affineLift (y.state t₁) ≠ affineLift (x.state t₁) := by
    intro h
    exact hdistinct.symm (congrArg liftTail h)
  have hfixed := stronglyMonotoneMap_strictlyContractsOnClass
    hliftOpen hliftConvex K (horizontalSubspace S) b hb hb0 hS hpointed
    (hstrict Δ hΔ) (hslices Δ hΔ) hyLift hxLift hdiffLift hdistinctLift
  have hxShift : evolution.evolve Δ (x.state t₁) = x.state t₂ := by
    have ht₁Exists := evolution.trajectory_exists x t₁ hxt₁
    have ht₂Exists := evolution.trajectory_exists x t₂ hxt₂
    calc
      evolution.evolve Δ (x.state t₁) =
          evolution.evolve Δ (evolution.evolve t₁ x.initial) := by
            rw [evolution.trajectory_eq_evolve x hxt₁]
      _ = evolution.evolve (t₁ + Δ) x.initial :=
        evolution.semigroup ht₁Exists (by simpa [Δ] using ht₂Exists)
      _ = evolution.evolve t₂ x.initial := by congr 2 <;> simp [Δ]
      _ = x.state t₂ := evolution.trajectory_eq_evolve x hxt₂
  have hyShift : evolution.evolve Δ (y.state t₁) = y.state t₂ := by
    have ht₁Exists := evolution.trajectory_exists y t₁ hyt₁
    have ht₂Exists := evolution.trajectory_exists y t₂ hyt₂
    calc
      evolution.evolve Δ (y.state t₁) =
          evolution.evolve Δ (evolution.evolve t₁ y.initial) := by
            rw [evolution.trajectory_eq_evolve y hyt₁]
      _ = evolution.evolve (t₁ + Δ) y.initial :=
        evolution.semigroup ht₁Exists (by simpa [Δ] using ht₂Exists)
      _ = evolution.evolve t₂ y.initial := by congr 2 <;> simp [Δ]
      _ = y.state t₂ := evolution.trajectory_eq_evolve y hyt₂
  change normLift (horizontalLift (x.state t₂ - y.state t₂)) <
    normLift (horizontalLift (x.state t₁ - y.state t₁))
  simpa only [liftedMap_affineLift, hxShift, hyShift,
    affineLift_sub_affineLift] using hfixed

end

end InterplayPaperLean
