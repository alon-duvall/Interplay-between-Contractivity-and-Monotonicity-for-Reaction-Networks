import InterplayPaperLean.MainTheoremInfrastructure.SNormalization
import InterplayPaperLean.MainTheoremInfrastructure.GeneratedCone
import InterplayPaperLean.MainTheoremInfrastructure.PMatrix
import InterplayPaperLean.MainTheoremInfrastructure.SignRegions
import Mathlib.Data.Fin.Tuple.Basic

/-! # Cross-polytope column classification

This is the finite combinatorial core of the `N ∈ S` case.
-/

namespace InterplayPaperLean

noncomputable section

def IsSignedUnit (a : ℝ) : Prop := a = 1 ∨ a = -1

def IsSignedBasis {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∃ i a, IsSignedUnit a ∧ v = Pi.single i a

def IsDoubleSignedBasis {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∃ i a, IsSignedUnit a ∧ v = Pi.single i (2 * a)

def IsTwoSignedBasis {n : ℕ} (v : Fin n → ℝ) : Prop :=
  ∃ i k a b, i ≠ k ∧ IsSignedUnit a ∧ IsSignedUnit b ∧
    v = Pi.single i a + Pi.single k b

def SignCompatibleWithColumn {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n) (v : Fin m → ℝ) : Prop :=
  ∀ i, 0 ≤ v i * A i j

theorem signedBasis_compatible_or_neg {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ) (j : Fin n)
    {v : Fin m → ℝ} (hv : IsSignedBasis v) :
    SignCompatibleWithColumn A j v ∨ SignCompatibleWithColumn A j (-v) := by
  rcases hv with ⟨i, a, ha, rfl⟩
  by_cases h : 0 ≤ a * A i j
  · left
    intro k
    by_cases hki : k = i
    · subst k
      simpa using h
    · simp [Pi.single_apply, hki]
  · right
    intro k
    by_cases hki : k = i
    · subst k
      simp only [Pi.neg_apply, Pi.single_eq_same]
      have : a * A i j < 0 := lt_of_not_ge h
      simpa only [neg_mul] using (neg_nonneg.mpr (le_of_lt this))
    · simp [Pi.single_apply, hki]

theorem sign_entry_of_ne_zero {m n : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    (hA : HasSignEntries A) {i j} (hne : A i j ≠ 0) : IsSignedUnit (A i j) := by
  rcases hA i j with h | h | h
  · exact Or.inr h
  · exact False.elim (hne h)
  · exact Or.inl h

theorem column_eq_zero_of_support_eq_empty {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} {j : Fin n}
    (h : columnSupport A j = ∅) : (fun i => A i j) = 0 := by
  funext i
  have : A i j = 0 := by
    by_contra hi
    have : i ∈ columnSupport A j := by simp [columnSupport, hi]
    rw [h] at this
    simp at this
  simp [this]

theorem normalized_column_classification {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : InS A) (j : Fin n) :
    (fun i => normalizeS A i j) = 0 ∨
      IsDoubleSignedBasis (fun i => normalizeS A i j) ∨
      IsTwoSignedBasis (fun i => normalizeS A i j) := by
  classical
  let support := columnSupport A j
  have hle : support.card ≤ 2 := hA.2 j
  have hcases : support.card = 0 ∨ support.card = 1 ∨ support.card = 2 := by omega
  rcases hcases with hzero | hone | htwo
  · left
    have hs : support = ∅ := Finset.card_eq_zero.mp hzero
    have hz := column_eq_zero_of_support_eq_empty (A := A) hs
    funext i
    have hi := congrFun hz i
    simp [normalizeS, sColumnScale, hzero, support] at hi ⊢
    exact hi
  · right; left
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hone
    have hii : A i j ≠ 0 := by
      have : i ∈ support := by simp [hi]
      simpa [support, columnSupport] using this
    obtain hai | hai := sign_entry_of_ne_zero hA.1 hii
    · refine ⟨i, 1, Or.inl rfl, ?_⟩
      funext k
      by_cases hki : k = i
      · subst k
        simp [normalizeS, sColumnScale, hone, support, hai]
      · have hk0 : A k j = 0 := by
          by_contra hk
          have hmem : k ∈ support := by simpa [support, columnSupport] using hk
          rw [hi] at hmem
          simpa using hki (Finset.mem_singleton.mp hmem)
        simp [normalizeS, hk0, hki]
    · refine ⟨i, -1, Or.inr rfl, ?_⟩
      funext k
      by_cases hki : k = i
      · subst k
        simp [normalizeS, sColumnScale, hone, support, hai]
      · have hk0 : A k j = 0 := by
          by_contra hk
          have hmem : k ∈ support := by simpa [support, columnSupport] using hk
          rw [hi] at hmem
          simpa using hki (Finset.mem_singleton.mp hmem)
        simp [normalizeS, hk0, hki]
  · right; right
    obtain ⟨i, k, hik, hs⟩ := Finset.card_eq_two.mp htwo
    have hii : A i j ≠ 0 := by
      have : i ∈ support := by simp [hs]
      simpa [support, columnSupport] using this
    have hkk : A k j ≠ 0 := by
      have : k ∈ support := by simp [hs]
      simpa [support, columnSupport] using this
    refine ⟨i, k, A i j, A k j, hik,
      sign_entry_of_ne_zero hA.1 hii, sign_entry_of_ne_zero hA.1 hkk, ?_⟩
    funext l
    have hscale : sColumnScale A j = 1 := by simp [sColumnScale, htwo, support]
    by_cases hli : l = i
    · subst l
      simp [normalizeS, hscale, hik]
    · by_cases hlk : l = k
      · subst l
        simp [normalizeS, hscale, hik, hli]
      · have hl0 : A l j = 0 := by
          by_contra hl
          have hmem : l ∈ support := by simpa [support, columnSupport] using hl
          rw [hs] at hmem
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmem
          exact hmem.elim hli hlk
        simp [normalizeS, hscale, hl0, hli, hlk]

theorem signedBasis_sub_double {n : ℕ} {v g : Fin n → ℝ}
    (hv : IsSignedBasis v) (hg : IsDoubleSignedBasis g)
    (halign : ∃ i, v i * g i > 0) : IsSignedBasis (v - g) := by
  rcases hv with ⟨i, a, ha, rfl⟩
  rcases hg with ⟨k, b, hb, rfl⟩
  rcases halign with ⟨l, hl⟩
  have hli : l = i := by
    by_contra hli
    simp [Pi.single_apply, hli] at hl
  have hlk : l = k := by
    by_contra hlk
    simp [Pi.single_apply, hlk] at hl
  subst l
  subst k
  have hab : a = b := by
    rcases ha with rfl | rfl
    · rcases hb with rfl | rfl
      · rfl
      · exact False.elim ((not_lt_of_ge (by norm_num)) hl)
    · rcases hb with rfl | rfl
      · exact False.elim ((not_lt_of_ge (by norm_num)) hl)
      · rfl
  subst b
  refine ⟨i, -a, ?_, ?_⟩
  · rcases ha with rfl | rfl <;> simp [IsSignedUnit]
  · funext l
    by_cases hli : l = i
    · subst l
      rcases ha with rfl | rfl <;> norm_num
    · simp [Pi.single_apply, hli]

theorem signedBasis_sub_two {n : ℕ} {v g : Fin n → ℝ}
    (hv : IsSignedBasis v) (hg : IsTwoSignedBasis g)
    (halign : ∃ i, v i * g i > 0) : IsSignedBasis (v - g) := by
  rcases hv with ⟨i, a, ha, rfl⟩
  rcases hg with ⟨p, q, b, c, hpq, hb, hc, rfl⟩
  rcases halign with ⟨l, hl⟩
  have hli : l = i := by
    by_contra hli
    simp [Pi.single_apply, hli] at hl
  subst l
  have hipq : i = p ∨ i = q := by
    by_cases hip : i = p
    · exact Or.inl hip
    · by_cases hiq : i = q
      · exact Or.inr hiq
      · simp [Pi.single_apply, hip, hiq] at hl
  rcases hipq with hip | hiq
  · subst p
    have hab : a = b := by
      rcases ha with rfl | rfl
      · rcases hb with rfl | rfl
        · rfl
        · exfalso
          have : (1 : ℝ) < 0 := by simpa [hpq] using hl
          exact (not_lt_of_ge (show (0 : ℝ) ≤ 1 by norm_num)) this
      · rcases hb with rfl | rfl
        · exfalso
          have : (1 : ℝ) < 0 := by simpa [hpq] using hl
          exact (not_lt_of_ge (show (0 : ℝ) ≤ 1 by norm_num)) this
        · rfl
    subst b
    refine ⟨q, -c, ?_, ?_⟩
    · rcases hc with rfl | rfl <;> simp [IsSignedUnit]
    · funext l
      by_cases hli : l = i
      · subst l
        simp [Pi.single_apply, hpq]
      · by_cases hlq : l = q
        · subst l
          rcases hc with rfl | rfl <;> simp [Pi.single_apply, hpq, hli]
        · simp [Pi.single_apply, hli, hlq]
  · subst q
    have hac : a = c := by
      rcases ha with rfl | rfl
      · rcases hc with rfl | rfl
        · rfl
        · exfalso
          have : (1 : ℝ) < 0 := by simpa [hpq] using hl
          exact (not_lt_of_ge (show (0 : ℝ) ≤ 1 by norm_num)) this
      · rcases hc with rfl | rfl
        · exfalso
          have : (1 : ℝ) < 0 := by simpa [hpq] using hl
          exact (not_lt_of_ge (show (0 : ℝ) ≤ 1 by norm_num)) this
        · rfl
    subst c
    refine ⟨p, -b, ?_, ?_⟩
    · rcases hb with rfl | rfl <;> simp [IsSignedUnit]
    · funext l
      by_cases hlp : l = p
      · subst l
        rcases hb with rfl | rfl <;> simp [Pi.single_apply, hpq]
      · by_cases hli : l = i
        · subst l
          simp [Pi.single_apply, hpq, hlp]
        · simp [Pi.single_apply, hli, hlp]

theorem signedBasis_sub_normalizedColumn {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : InS A) (j : Fin n)
    {v : Fin m → ℝ} (hv : IsSignedBasis v)
    (halign : ∃ i, v i * normalizeS A i j > 0) :
    IsSignedBasis (v - fun i => normalizeS A i j) := by
  rcases normalized_column_classification hA j with hz | hd | ht
  · rw [hz]
    simpa using hv
  · exact signedBasis_sub_double hv hd halign
  · exact signedBasis_sub_two hv ht halign

theorem signedBasis_neg {n : ℕ} {v : Fin n → ℝ}
    (hv : IsSignedBasis v) : IsSignedBasis (-v) := by
  rcases hv with ⟨i, a, ha, rfl⟩
  refine ⟨i, -a, ?_, ?_⟩
  · rcases ha with rfl | rfl <;> simp [IsSignedUnit]
  · funext l
    by_cases hli : l = i
    · subst l
      rcases ha with rfl | rfl <;> norm_num
    · simp [Pi.single_apply, hli]

theorem signedBasis_add_normalizedColumn {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : InS A) (j : Fin n)
    {v : Fin m → ℝ} (hv : IsSignedBasis v)
    (halign : ∃ i, v i * normalizeS A i j < 0) :
    IsSignedBasis (v + fun i => normalizeS A i j) := by
  have hnegAlign : ∃ i, (-v) i * normalizeS A i j > 0 := by
    rcases halign with ⟨i, hi⟩
    exact ⟨i, by simpa using (neg_pos.mpr hi)⟩
  have hsub := signedBasis_sub_normalizedColumn hA j (signedBasis_neg hv) hnegAlign
  have hneg := signedBasis_neg hsub
  convert hneg using 1
  funext i
  simp [add_comm]

/-- The full signed-standard-basis set is closed under every permissible
addition/subtraction operation for a normalized `S` matrix. -/
theorem crossPolytope_closed {m n : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ} (hA : InS A)
    {v : Fin m → ℝ} (hv : IsSignedBasis v) (j : Fin n) :
    ((∃ i, v i * normalizeS A i j > 0) →
      IsSignedBasis (v - fun i => normalizeS A i j)) ∧
    ((∃ i, v i * normalizeS A i j < 0) →
      IsSignedBasis (v + fun i => normalizeS A i j)) :=
  ⟨signedBasis_sub_normalizedColumn hA j hv,
    signedBasis_add_normalizedColumn hA j hv⟩

def liftedSignedBasisSet (n : ℕ) : Set (Fin (n + 1) → ℝ) :=
  {0} ∪ {z | ∃ v, IsSignedBasis v ∧ z = Fin.cons 1 v}

theorem zero_mem_liftedSignedBasisSet (n : ℕ) :
    (0 : Fin (n + 1) → ℝ) ∈ liftedSignedBasisSet n := by
  simp [liftedSignedBasisSet]

def crossPolytopeLiftCone (n : ℕ) : ClosedConvexCone (Fin (n + 1) → ℝ) :=
  closedConicHull (liftedSignedBasisSet n) (zero_mem_liftedSignedBasisSet n)

theorem signedBasis_lift_mem_crossPolytopeLiftCone {n : ℕ}
    {v : Fin n → ℝ} (hv : IsSignedBasis v) :
    Fin.cons 1 v ∈ crossPolytopeLiftCone n := by
  apply subset_closedConicHull
  exact Or.inr ⟨v, hv, rfl⟩

def mappedLiftedSignedBasisSet {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) : Set (Fin (m + 1) → ℝ) :=
  {0} ∪ {z | ∃ v, IsSignedBasis v ∧ z = Fin.cons 1 (P.mulVec v)}

theorem zero_mem_mappedLiftedSignedBasisSet {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) :
    (0 : Fin (m + 1) → ℝ) ∈ mappedLiftedSignedBasisSet P := by
  simp [mappedLiftedSignedBasisSet]

def mappedCrossPolytopeLiftCone {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) : ClosedConvexCone (Fin (m + 1) → ℝ) :=
  closedConicHull (mappedLiftedSignedBasisSet P)
    (zero_mem_mappedLiftedSignedBasisSet P)

theorem mapped_signedBasis_lift_mem {m n : ℕ}
    (P : Matrix (Fin m) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : IsSignedBasis v) :
    Fin.cons 1 (P.mulVec v) ∈ mappedCrossPolytopeLiftCone P := by
  apply subset_closedConicHull
  exact Or.inr ⟨v, hv, rfl⟩

theorem mapped_signCompatible_inQOne
    {species intermediate reactions : ℕ}
    (network : ReactionNetwork species reactions) (hnc : network.IsNonCatalytic)
    (P : Matrix (Fin species) (Fin intermediate) ℝ) (hP : InP P)
    (A : Matrix (Fin intermediate) (Fin reactions) ℝ)
    (hstoich : network.stoichiometricMatrix = P * A)
    (r : Fin reactions) {v : Fin intermediate → ℝ}
    (hv : SignCompatibleWithColumn A r v) :
    network.InQOne r (P.mulVec v) := by
  rw [ReactionNetwork.InQOne]
  split
  · intro i
    rw [hstoich]
    exact inP_preserves_column_sign_product hP A v r hv i
  · intro i _hi
    rw [hstoich]
    exact inP_preserves_column_sign_product hP A v r hv i

end

end InterplayPaperLean
