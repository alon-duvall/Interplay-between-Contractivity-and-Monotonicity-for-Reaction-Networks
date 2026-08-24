import InterplayPaperLean.CorrectedPaper

namespace VerifiedCorrection
open InterplayPaperLean

example {t : ℝ} (ht : t < 1) :
    boundaryPoint t ∈ intrinsicInterior ℝ
      (boundaryNetwork.StoichiometricClass boundaryInitial) :=
  correctedPaper_halfLine_mem_relativeInterior ht

#print axioms InterplayPaperLean.correctedPaper_halfLine_mem_relativeInterior
end VerifiedCorrection
