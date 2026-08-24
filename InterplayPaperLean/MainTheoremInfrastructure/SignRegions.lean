import InterplayPaperLean.MainTheoremStatement.Kinetics
import InterplayPaperLean.ReactionNetworks.Stoichiometry

/-! # Sign regions for reaction vectors

These are the paper's `Q₁`, `Q₂`, `Q₁⁺`, and `Q₁⁻` regions, stated using
the reactant/product data retained by `ReactionNetwork`.
-/

namespace InterplayPaperLean

namespace ReactionNetwork

def InQOne {species reactions : ℕ} (network : ReactionNetwork species reactions)
    (r : Fin reactions) (v : Fin species → ℝ) : Prop :=
  if network.reversible r then
    ∀ s, 0 ≤ v s * network.stoichiometricMatrix s r
  else
    ∀ s, network.reactantComplex s r > 0 →
      0 ≤ v s * network.stoichiometricMatrix s r

def InQTwo {species reactions : ℕ} (network : ReactionNetwork species reactions)
    (r : Fin reactions) (v : Fin species → ℝ) : Prop :=
  if network.reversible r then
    ∀ s, v s * network.stoichiometricMatrix s r = 0
  else
    ∀ s, network.reactantComplex s r > 0 →
      v s * network.stoichiometricMatrix s r = 0

def InQOnePos {species reactions : ℕ} (network : ReactionNetwork species reactions)
    (r : Fin reactions) (v : Fin species → ℝ) : Prop :=
  network.InQOne r v ∧ ¬network.InQTwo r v

def InQOneNeg {species reactions : ℕ} (network : ReactionNetwork species reactions)
    (r : Fin reactions) (v : Fin species → ℝ) : Prop :=
  network.InQOnePos r (-v)

theorem inQTwo_imp_inQOne {species reactions : ℕ}
    (network : ReactionNetwork species reactions) (r : Fin reactions)
    (v : Fin species → ℝ) : network.InQTwo r v → network.InQOne r v := by
  simp only [InQTwo, InQOne]
  split <;> simp_all [le_of_eq]

theorem inQOne_zero {species reactions : ℕ}
    (network : ReactionNetwork species reactions) (r : Fin reactions) :
    network.InQOne r 0 := by
  simp [InQOne]

theorem inQTwo_zero {species reactions : ℕ}
    (network : ReactionNetwork species reactions) (r : Fin reactions) :
    network.InQTwo r 0 := by
  simp [InQTwo]

theorem inQTwo_iff_neg {species reactions : ℕ}
    (network : ReactionNetwork species reactions) (r : Fin reactions)
    (v : Fin species → ℝ) :
    network.InQTwo r (-v) ↔ network.InQTwo r v := by
  simp only [InQTwo]
  split <;> simp_all [mul_eq_zero]

theorem inQOneNeg_iff {species reactions : ℕ}
    (network : ReactionNetwork species reactions) (r : Fin reactions)
    (v : Fin species → ℝ) :
    network.InQOneNeg r v ↔ network.InQOne r (-v) ∧ ¬network.InQTwo r v := by
  simp [InQOneNeg, InQOnePos, inQTwo_iff_neg]

theorem admissible_partialRate_mul_nonpos {species reactions : ℕ}
    (network : ReactionNetwork species reactions) (hnc : network.IsNonCatalytic)
    (kinetics : Kinetics species reactions) (hadm : kinetics.IsAdmissible network)
    {x : Fin species → ℝ} (hx : x ∈ NonnegativeOrthant species)
    (r : Fin reactions) {v : Fin species → ℝ} (hv : network.InQOne r v)
    (s : Fin species) : kinetics.partialRate x r s * v s ≤ 0 := by
  have h := hadm x hx r
  by_cases hrev : network.reversible r
  · simp only [hrev, ↓reduceIte, InQOne] at h hv
    rcases h with ⟨_, _, hreactant, hproduct, hother, _, _⟩
    rcases lt_trichotomy (network.stoichiometricMatrix s r) 0 with hneg | hzero | hpos
    · have hr : 0 < network.reactantComplex s r :=
        (network.stoichiometricMatrix_neg_iff_reactant_pos hnc s r).mp hneg
      exact mul_nonpos_of_nonneg_of_nonpos (hreactant s hr)
        (nonpos_of_mul_nonneg_left (hv s) hneg)
    · have hr0 : network.reactantComplex s r = 0 := by
        apply le_antisymm
        · apply le_of_not_gt
          intro hr
          exact (ne_of_lt ((network.stoichiometricMatrix_neg_iff_reactant_pos hnc s r).mpr hr))
            hzero
        · exact network.reactant_nonnegative s r
      have hp0 : network.productComplex s r = 0 := by
        apply le_antisymm
        · apply le_of_not_gt
          intro hp
          exact (ne_of_gt ((network.stoichiometricMatrix_pos_iff_product_pos hnc s r).mpr hp))
            hzero
        · exact network.product_nonnegative s r
      simp [hother s hr0 hp0]
    · have hp : 0 < network.productComplex s r :=
        (network.stoichiometricMatrix_pos_iff_product_pos hnc s r).mp hpos
      exact mul_nonpos_of_nonpos_of_nonneg (hproduct s hp)
        (nonneg_of_mul_nonneg_left (hv s) hpos)
  · simp only [hrev, Bool.false_eq_true, ↓reduceIte, InQOne] at h hv
    rcases h with ⟨_, hreactant, hother, _⟩
    by_cases hr : 0 < network.reactantComplex s r
    · have hneg : network.stoichiometricMatrix s r < 0 :=
        (network.stoichiometricMatrix_neg_iff_reactant_pos hnc s r).mpr hr
      exact mul_nonpos_of_nonneg_of_nonpos (hreactant s hr)
        (nonpos_of_mul_nonneg_left (hv s hr) hneg)
    · have hr0 : network.reactantComplex s r = 0 :=
        le_antisymm (le_of_not_gt hr) (network.reactant_nonnegative s r)
      simp [hother s hr0]

theorem admissible_partialRate_dot_nonpos {species reactions : ℕ}
    (network : ReactionNetwork species reactions) (hnc : network.IsNonCatalytic)
    (kinetics : Kinetics species reactions) (hadm : kinetics.IsAdmissible network)
    {x : Fin species → ℝ} (hx : x ∈ NonnegativeOrthant species)
    (r : Fin reactions) {v : Fin species → ℝ} (hv : network.InQOne r v) :
    ∑ s, kinetics.partialRate x r s * v s ≤ 0 := by
  exact Finset.sum_nonpos fun s _ =>
    network.admissible_partialRate_mul_nonpos hnc kinetics hadm hx r hv s

end ReactionNetwork

end InterplayPaperLean
