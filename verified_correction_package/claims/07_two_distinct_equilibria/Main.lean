import InterplayPaperLean.CorrectedPaper

namespace VerifiedCorrection
open InterplayPaperLean

example :
    boundaryInitial ≠ boundarySecond ∧
    boundaryInitial ∈ intrinsicInterior ℝ
        (boundaryNetwork.StoichiometricClass boundaryInitial) ∧
    boundarySecond ∈ intrinsicInterior ℝ
        (boundaryNetwork.StoichiometricClass boundaryInitial) ∧
    boundaryKinetics.vectorField boundaryNetwork boundaryInitial = 0 ∧
    boundaryKinetics.vectorField boundaryNetwork boundarySecond = 0 :=
  correctedPaper_two_distinct_equilibria

#print axioms InterplayPaperLean.correctedPaper_two_distinct_equilibria
end VerifiedCorrection
