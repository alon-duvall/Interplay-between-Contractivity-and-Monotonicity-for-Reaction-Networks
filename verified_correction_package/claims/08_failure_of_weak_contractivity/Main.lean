import InterplayPaperLean.CorrectedPaper

namespace VerifiedCorrection
open InterplayPaperLean

example : ¬ WeaklyContractiveOn boundaryNetwork boundaryKinetics
    (intrinsicInterior ℝ
      (boundaryNetwork.StoichiometricClass boundaryInitial)) :=
  boundaryNetwork_not_weaklyContractiveOn

example : ¬ IsWeaklyContractive boundaryNetwork :=
  boundaryNetwork_not_weaklyContractive

#print axioms InterplayPaperLean.boundaryNetwork_not_weaklyContractiveOn
#print axioms InterplayPaperLean.boundaryNetwork_not_weaklyContractive
end VerifiedCorrection
