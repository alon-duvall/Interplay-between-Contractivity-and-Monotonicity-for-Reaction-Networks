import InterplayPaperLean.MainTheorem
import InterplayPaperLean.ReactionNetworks.Stoichiometry
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A boundary-class counterexample to the stated main theorem. -/

namespace InterplayPaperLean

open ReactionNetwork

noncomputable section

def boundaryNetwork : ReactionNetwork 4 2 where
  reactantComplex := !![1, 0; 0, 1; 1, 0; 0, 1]
  productComplex := !![0, 1; 1, 0; 0, 0; 0, 0]
  reactant_nonnegative := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  product_nonnegative := by
    intro i j
    fin_cases i <;> fin_cases j <;> norm_num
  reversible := fun _ => false
  species_participates := by
    intro i
    fin_cases i
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩
    · exact ⟨0, by norm_num⟩
    · exact ⟨1, by norm_num⟩

def boundaryStoich : Matrix (Fin 4) (Fin 2) ℝ :=
  !![-1, 1; 1, -1; -1, 0; 0, -1]

theorem boundaryNetwork_stoich :
    boundaryNetwork.stoichiometricMatrix = boundaryStoich := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [boundaryNetwork,
    boundaryStoich, ReactionNetwork.stoichiometricMatrix]

theorem boundaryNetwork_nonCatalytic : boundaryNetwork.IsNonCatalytic := by
  intro i j
  fin_cases i <;> fin_cases j <;> norm_num [boundaryNetwork]

theorem boundaryStoich_inSTranspose : InSTranspose boundaryStoich := by
  constructor
  · intro i j
    fin_cases i <;> fin_cases j <;> norm_num [boundaryStoich]
  · intro j
    calc
      (Finset.univ.filter fun i => boundaryStoich.transpose i j ≠ 0).card ≤
          (Finset.univ : Finset (Fin 2)).card :=
        Finset.card_le_card (Finset.filter_subset _ _)
      _ = 2 := by simp

theorem boundaryNetwork_riStrong :
    boundaryNetwork.IsRIGraphStronglyConnected := by
  intro i j
  fin_cases i <;> fin_cases j
  · exact Relation.ReflTransGen.refl
  · apply Relation.ReflTransGen.single
    refine ⟨1, ?_, ?_⟩
    · norm_num [boundaryNetwork_stoich, boundaryStoich]
    · norm_num [boundaryNetwork_stoich, boundaryStoich]
  · apply Relation.ReflTransGen.single
    refine ⟨0, ?_, ?_⟩
    · norm_num [boundaryNetwork_stoich, boundaryStoich]
    · norm_num [boundaryNetwork_stoich, boundaryStoich]
  · exact Relation.ReflTransGen.refl

def boundaryP : Matrix (Fin 4) (Fin 4) ℝ := 1
def boundaryD : Matrix (Fin 2) (Fin 2) ℝ := 1

theorem boundaryP_inP : InP boundaryP := by
  constructor
  · intro i
    classical
    have hfilter : (Finset.univ.filter fun j : Fin 4 => boundaryP i j ≠ 0) = {i} := by
      ext j
      simp [boundaryP, Matrix.one_apply, eq_comm]
    rw [hfilter]
    simp
  · intro j
    exact ⟨j, by simp [boundaryP]⟩

theorem boundaryD_inD : InD boundaryD := by
  constructor
  · intro i j hij
    simp [boundaryD, hij]
  · intro i
    simp [boundaryD]

theorem boundary_factorization :
    boundaryNetwork.stoichiometricMatrix = boundaryP * boundaryStoich * boundaryD := by
  rw [boundaryNetwork_stoich]
  simp [boundaryP, boundaryD]

def boundaryInitial : Fin 4 → ℝ := ![0, 0, 1, 1]
def boundarySecond : Fin 4 → ℝ := ![0, 0, 1 / 2, 1 / 2]

def boundaryRate (x : Fin 4 → ℝ) (r : Fin 2) : ℝ :=
  if r = 0 then x 0 * x 2 else x 1 * x 3

def boundaryKinetics : Kinetics 4 2 where
  rate := boundaryRate
  contDiff_rate := by
    apply contDiff_pi'
    intro r
    fin_cases r <;> simp [boundaryRate] <;> fun_prop

theorem boundaryKinetics_partialRate (x : Fin 4 → ℝ) (r : Fin 2) (s : Fin 4) :
    boundaryKinetics.partialRate x r s =
      if r = 0 ∧ s = 0 then x 2 else
      if r = 0 ∧ s = 2 then x 0 else
      if r = 1 ∧ s = 1 then x 3 else
      if r = 1 ∧ s = 3 then x 1 else 0 := by
  have h₀ := (hasFDerivAt_apply (𝕜 := ℝ) 0 x).mul
    (hasFDerivAt_apply (𝕜 := ℝ) 2 x)
  have h₁ := (hasFDerivAt_apply (𝕜 := ℝ) 1 x).mul
    (hasFDerivAt_apply (𝕜 := ℝ) 3 x)
  have hf₀ : fderiv ℝ (fun y : Fin 4 → ℝ => y 0 * y 2) x =
      x 0 • ContinuousLinearMap.proj 2 + x 2 • ContinuousLinearMap.proj 0 := by
    have heq : ((fun y : Fin 4 → ℝ => y 0) * (fun y => y 2)) =
        (fun y => y 0 * y 2) := by
      funext y
      rfl
    rw [← heq]
    exact h₀.fderiv
  have hf₁ : fderiv ℝ (fun y : Fin 4 → ℝ => y 1 * y 3) x =
      x 1 • ContinuousLinearMap.proj 3 + x 3 • ContinuousLinearMap.proj 1 := by
    have heq : ((fun y : Fin 4 → ℝ => y 1) * (fun y => y 3)) =
        (fun y => y 1 * y 3) := by
      funext y
      rfl
    rw [← heq]
    exact h₁.fderiv
  simp only [Kinetics.partialRate, boundaryKinetics]
  rw [fderiv_pi (fun i => by fin_cases i <;> simp [boundaryRate] <;> fun_prop)]
  fin_cases r
  · fin_cases s <;> simp [boundaryRate, hf₀, Pi.single_apply]
  · fin_cases s <;> simp [boundaryRate, hf₁, Pi.single_apply]

theorem boundaryKinetics_admissible :
    boundaryKinetics.IsAdmissible boundaryNetwork := by
  intro x hx r
  have hx0 := hx 0
  have hx1 := hx 1
  have hx2 := hx 2
  have hx3 := hx 3
  simp only [boundaryNetwork, Bool.false_eq_true, ↓reduceIte]
  fin_cases r
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro hmissing
      by_cases h0 : x 0 = 0
      · simp [boundaryKinetics, boundaryRate, h0]
      by_cases h2 : x 2 = 0
      · simp [boundaryKinetics, boundaryRate, h2]
      exfalso
      apply hmissing
      intro s hs
      fin_cases s <;> norm_num [boundaryNetwork] at hs
      all_goals norm_num
      · exact lt_of_le_of_ne hx0 (Ne.symm h0)
      · exact lt_of_le_of_ne hx2 (Ne.symm h2)
    · intro s hs
      rw [boundaryKinetics_partialRate]
      fin_cases s <;> simp_all [boundaryNetwork, Fin.ext_iff]
    · intro s hs
      rw [boundaryKinetics_partialRate]
      fin_cases s <;> simp_all [boundaryNetwork, Fin.ext_iff]
    · intro hpresent s hs
      have hp0 : 0 < x 0 := hpresent 0 (by norm_num [boundaryNetwork])
      have hp2 : 0 < x 2 := by
        apply hpresent 2
        change (0 : ℝ) < 1
        norm_num
      rw [boundaryKinetics_partialRate]
      fin_cases s <;> norm_num [boundaryNetwork] at hs
      all_goals norm_num
      · exact hp2
      · exact hp0
  · refine ⟨?_, ?_, ?_, ?_⟩
    · intro hmissing
      by_cases h1 : x 1 = 0
      · simp [boundaryKinetics, boundaryRate, h1]
      by_cases h3 : x 3 = 0
      · simp [boundaryKinetics, boundaryRate, h3]
      exfalso
      apply hmissing
      intro s hs
      fin_cases s <;> norm_num [boundaryNetwork] at hs
      all_goals norm_num
      · exact lt_of_le_of_ne hx1 (Ne.symm h1)
      · exact lt_of_le_of_ne hx3 (Ne.symm h3)
    · intro s hs
      rw [boundaryKinetics_partialRate]
      fin_cases s <;> simp_all [boundaryNetwork, Fin.ext_iff]
    · intro s hs
      rw [boundaryKinetics_partialRate]
      fin_cases s <;> simp_all [boundaryNetwork, Fin.ext_iff]
    · intro hpresent s hs
      have hp1 : 0 < x 1 := hpresent 1 (by norm_num [boundaryNetwork])
      have hp3 : 0 < x 3 := by
        apply hpresent 3
        change (0 : ℝ) < 1
        norm_num
      rw [boundaryKinetics_partialRate]
      fin_cases s <;> norm_num [boundaryNetwork] at hs
      all_goals norm_num
      · exact hp3
      · exact hp1

def boundaryPoint (t : ℝ) : Fin 4 → ℝ := ![0, 0, 1 - t, 1 - t]

@[simp] theorem boundaryPoint_zero : boundaryPoint 0 = boundaryInitial := by
  ext i
  fin_cases i <;> norm_num [boundaryPoint, boundaryInitial]

@[simp] theorem boundaryPoint_half : boundaryPoint (1 / 2) = boundarySecond := by
  ext i
  fin_cases i <;> norm_num [boundaryPoint, boundarySecond]

theorem boundaryPoint_mem_class {t : ℝ} (ht : t ≤ 1) :
    boundaryPoint t ∈ boundaryNetwork.StoichiometricClass boundaryInitial := by
  refine ⟨?_, ![t, t], ?_⟩
  · intro i
    fin_cases i <;> simp [boundaryPoint] <;> linarith
  · rw [boundaryNetwork_stoich]
    ext i
    fin_cases i <;> norm_num [boundaryPoint, boundaryInitial,
      boundaryStoich, Matrix.mulVec, dotProduct] <;> ring

theorem mem_boundary_class_iff (x : Fin 4 → ℝ) :
    x ∈ boundaryNetwork.StoichiometricClass boundaryInitial ↔
      ∃ t ≤ (1 : ℝ), x = boundaryPoint t := by
  constructor
  · rintro ⟨hx, c, hc⟩
    have hA : x 0 = -c 0 + c 1 := by
      rw [hc, boundaryNetwork_stoich]
      norm_num [boundaryInitial, boundaryStoich, Matrix.mulVec, dotProduct]
    have hB : x 1 = c 0 - c 1 := by
      rw [hc, boundaryNetwork_stoich]
      norm_num [boundaryInitial, boundaryStoich, Matrix.mulVec, dotProduct]
      ring
    have hcEq : c 0 = c 1 := by
      have hxA := hx 0
      have hxB := hx 1
      rw [hA] at hxA
      rw [hB] at hxB
      linarith
    refine ⟨c 0, ?_, ?_⟩
    · have hxX := hx 2
      have hxXeq : x 2 = 1 - c 0 := by
        have hcoord := congrFun hc (2 : Fin 4)
        rw [boundaryNetwork_stoich] at hcoord
        norm_num [boundaryInitial, boundaryStoich, Matrix.mulVec, dotProduct] at hcoord
        change x 2 = 1 + -c 0 at hcoord
        linarith
      rw [hxXeq] at hxX
      linarith
    · rw [hc, boundaryNetwork_stoich]
      ext i
      fin_cases i <;> norm_num [boundaryInitial, boundaryPoint,
        boundaryStoich, Matrix.mulVec, dotProduct, hcEq] <;> ring
  · rintro ⟨t, ht, rfl⟩
    exact boundaryPoint_mem_class ht

theorem boundaryPoint_eq_lineMap (t : ℝ) :
    boundaryPoint t = AffineMap.lineMap boundaryInitial (boundaryPoint 1) t := by
  ext i
  fin_cases i <;> norm_num [boundaryPoint, boundaryInitial, AffineMap.lineMap_apply] <;> ring

theorem affineSpan_boundaryClass :
    affineSpan ℝ (boundaryNetwork.StoichiometricClass boundaryInitial) =
      affineSpan ℝ ({boundaryInitial, boundaryPoint 1} : Set (Fin 4 → ℝ)) := by
  apply le_antisymm
  · rw [affineSpan_le]
    intro x hx
    rcases (mem_boundary_class_iff x).mp hx with ⟨t, -, rfl⟩
    rw [boundaryPoint_eq_lineMap t]
    exact AffineMap.lineMap_mem_affineSpan_pair t boundaryInitial (boundaryPoint 1)
  · apply affineSpan_pair_le_of_mem_of_mem
    · apply mem_affineSpan
      simpa using boundaryPoint_mem_class (t := 0) (by norm_num)
    · apply mem_affineSpan
      exact boundaryPoint_mem_class le_rfl

theorem boundaryPoint_mem_intrinsicInterior {t : ℝ} (ht : t < 1) :
    boundaryPoint t ∈ intrinsicInterior ℝ
      (boundaryNetwork.StoichiometricClass boundaryInitial) := by
  let C := boundaryNetwork.StoichiometricClass boundaryInitial
  let y : affineSpan ℝ C :=
    ⟨boundaryPoint t, subset_affineSpan ℝ C (boundaryPoint_mem_class ht.le)⟩
  refine ⟨y, ?_, rfl⟩
  let U : Set (affineSpan ℝ C) := {z | 0 < (z : Fin 4 → ℝ) 2}
  have hUopen : IsOpen U := by
    exact isOpen_lt continuous_const (continuous_apply 2 |>.comp continuous_subtype_val)
  have hyU : y ∈ U := by
    change 0 < 1 - t
    linarith
  apply mem_interior_iff_mem_nhds.mpr
  refine Filter.mem_of_superset (hUopen.mem_nhds hyU) ?_
  intro z hz
  change (z : Fin 4 → ℝ) ∈ C
  have hzline : (z : Fin 4 → ℝ) ∈
      affineSpan ℝ ({boundaryInitial, boundaryPoint 1} : Set (Fin 4 → ℝ)) := by
    rw [← affineSpan_boundaryClass]
    exact z.property
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hzline
  rcases hzline with ⟨r, hr⟩
  have hzcoord : (z : Fin 4 → ℝ) 2 = 1 - r := by
    rw [← hr, ← boundaryPoint_eq_lineMap r]
    rfl
  have hrlt : r < 1 := by
    change 0 < (z : Fin 4 → ℝ) 2 at hz
    rw [hzcoord] at hz
    linarith
  rw [← hr, ← boundaryPoint_eq_lineMap r]
  exact boundaryPoint_mem_class hrlt.le

theorem boundaryInitial_mem_intrinsicInterior :
    boundaryInitial ∈ intrinsicInterior ℝ
      (boundaryNetwork.StoichiometricClass boundaryInitial) := by
  simpa only [boundaryPoint_zero] using
    (boundaryPoint_mem_intrinsicInterior (t := 0) (by norm_num))

theorem boundarySecond_mem_intrinsicInterior :
    boundarySecond ∈ intrinsicInterior ℝ
      (boundaryNetwork.StoichiometricClass boundaryInitial) := by
  simpa only [boundaryPoint_half] using
    (boundaryPoint_mem_intrinsicInterior (t := (1 / 2 : ℝ)) (by norm_num))

theorem boundaryRate_point_zero (t : ℝ) : boundaryKinetics.rate (boundaryPoint t) = 0 := by
  funext r
  fin_cases r <;> simp [boundaryKinetics, boundaryRate, boundaryPoint]

theorem boundaryVectorField_point_zero (t : ℝ) :
    boundaryKinetics.vectorField boundaryNetwork (boundaryPoint t) = 0 := by
  simp [Kinetics.vectorField, boundaryRate_point_zero]

def boundaryTrajectory (t : ℝ) : Trajectory boundaryNetwork boundaryKinetics where
  timeDomain := Set.Ici 0
  state := fun _ => boundaryPoint t
  zero_mem := by simp
  nonnegative_time := by intro u hu; exact hu
  interval_timeDomain := Set.ordConnected_Ici
  solves := by
    intro u hu
    simpa [boundaryVectorField_point_zero] using
      (hasDerivWithinAt_const (x := u) (s := Set.Ici (0 : ℝ)) (c := boundaryPoint t))

@[simp] theorem boundaryTrajectory_initial (t : ℝ) :
    (boundaryTrajectory t).initial = boundaryPoint t := by
  simp [Trajectory.initial, boundaryTrajectory]

theorem boundaryInitial_ne_boundarySecond : boundaryInitial ≠ boundarySecond := by
  intro h
  have h2 := congrFun h 2
  change (1 : ℝ) = 1 / 2 at h2
  norm_num at h2

theorem boundaryNetwork_not_weaklyContractiveOn :
    ¬ WeaklyContractiveOn boundaryNetwork boundaryKinetics
      (intrinsicInterior ℝ (boundaryNetwork.StoichiometricClass boundaryInitial)) := by
  rintro ⟨norm, hcontract⟩
  let x := boundaryTrajectory 0
  let y := boundaryTrajectory (1 / 2)
  have hxstay : x.StaysIn
      (intrinsicInterior ℝ (boundaryNetwork.StoichiometricClass boundaryInitial)) := by
    intro u hu
    change boundaryPoint 0 ∈ _
    simpa only [boundaryPoint_zero] using boundaryInitial_mem_intrinsicInterior
  have hystay : y.StaysIn
      (intrinsicInterior ℝ (boundaryNetwork.StoichiometricClass boundaryInitial)) := by
    intro u hu
    change boundaryPoint (1 / 2) ∈ _
    simpa only [boundaryPoint_half] using boundarySecond_mem_intrinsicInterior
  have hxy : x.initial ≠ y.initial := by
    change boundaryPoint 0 ≠ boundaryPoint (1 / 2)
    simpa only [boundaryPoint_zero, boundaryPoint_half] using
      boundaryInitial_ne_boundarySecond
  have hstrict := hcontract x y hxstay hystay hxy
    0 (by change 0 ∈ Set.Ici (0 : ℝ); simp)
      (by change 0 ∈ Set.Ici (0 : ℝ); simp)
    1 (by change 1 ∈ Set.Ici (0 : ℝ); simp)
      (by change 1 ∈ Set.Ici (0 : ℝ); simp) (by norm_num)
  change norm (boundaryPoint 0 - boundaryPoint (1 / 2)) <
    norm (boundaryPoint 0 - boundaryPoint (1 / 2)) at hstrict
  exact (lt_irrefl _ hstrict)

theorem boundaryInitial_nonnegative :
    boundaryInitial ∈ NonnegativeOrthant 4 := by
  intro i
  fin_cases i <;> norm_num [boundaryInitial]

theorem boundaryNetwork_not_weaklyContractive :
    ¬ IsWeaklyContractive boundaryNetwork := by
  intro h
  exact boundaryNetwork_not_weaklyContractiveOn
    (h boundaryKinetics boundaryKinetics_admissible boundaryInitial
      boundaryInitial_nonnegative)

/-- The formal statement of the paper's main theorem is false. -/
theorem not_mainTheoremClaim : ¬ MainTheoremClaim := by
  intro hmain
  apply boundaryNetwork_not_weaklyContractive
  exact hmain boundaryNetwork boundaryP boundaryStoich boundaryD
    boundaryNetwork_nonCatalytic boundary_factorization boundaryP_inP
    (Or.inr boundaryStoich_inSTranspose) boundaryD_inD boundaryNetwork_riStrong

end

end InterplayPaperLean
