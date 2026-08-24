import InterplayPaperLean.CorrectedPaper

namespace VerifiedCorrection
open InterplayPaperLean

example {t : ℝ} (ht : t < 1) :
    boundaryPoint t ∈ intrinsicInterior ℝ
        (boundaryNetwork.StoichiometricClass boundaryInitial) ∧
      boundaryKinetics.vectorField boundaryNetwork (boundaryPoint t) = 0 :=
  correctedPaper_halfLine_equilibrium ht

example : Function.Injective
    (fun t : Set.Iio (1 : ℝ) => boundaryPoint t) :=
  correctedPaper_equilibriumFamily_injective

#print axioms InterplayPaperLean.correctedPaper_halfLine_equilibrium
#print axioms InterplayPaperLean.correctedPaper_equilibriumFamily_injective
end VerifiedCorrection
