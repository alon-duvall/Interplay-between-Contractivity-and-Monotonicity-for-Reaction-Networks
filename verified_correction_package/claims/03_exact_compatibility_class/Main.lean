import InterplayPaperLean.CorrectedPaper

namespace VerifiedCorrection
open InterplayPaperLean

example (x : Fin 4 → ℝ) :
    x ∈ boundaryNetwork.StoichiometricClass boundaryInitial ↔
      ∃ t ≤ (1 : ℝ), x = boundaryPoint t :=
  correctedPaper_compatibilityClass_exact x

#print axioms InterplayPaperLean.correctedPaper_compatibilityClass_exact
end VerifiedCorrection
