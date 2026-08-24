import InterplayPaperLean.CorrectedPaper

namespace VerifiedCorrection
open InterplayPaperLean

example : boundaryKinetics.IsAdmissible boundaryNetwork :=
  boundaryKinetics_admissible

#print axioms InterplayPaperLean.boundaryKinetics_admissible
end VerifiedCorrection
