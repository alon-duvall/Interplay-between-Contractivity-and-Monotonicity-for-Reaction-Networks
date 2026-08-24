import InterplayPaperLean.CorrectedPaper

namespace VerifiedCorrection
open InterplayPaperLean

example {x : Fin 4 → ℝ}
    (hx : x ∈ boundaryNetwork.StoichiometricClass boundaryInitial) :
    x 0 = 0 ∧ x 1 = 0 :=
  correctedPaper_class_trappedInBoundaryFace hx

#print axioms InterplayPaperLean.correctedPaper_class_trappedInBoundaryFace
end VerifiedCorrection
