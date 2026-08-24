import InterplayPaperLean.CorrectedPaper

namespace VerifiedCorrection
open InterplayPaperLean

example : boundaryNetwork.IsNonCatalytic := boundaryNetwork_nonCatalytic
example : boundaryNetwork.stoichiometricMatrix =
    boundaryP * boundaryStoich * boundaryD := boundary_factorization
example : InP boundaryP := boundaryP_inP
example : InN boundaryStoich := Or.inr boundaryStoich_inSTranspose
example : InD boundaryD := boundaryD_inD
example : boundaryNetwork.IsRIGraphStronglyConnected := boundaryNetwork_riStrong

#print axioms InterplayPaperLean.boundaryNetwork_nonCatalytic
#print axioms InterplayPaperLean.boundary_factorization
#print axioms InterplayPaperLean.boundaryNetwork_riStrong
end VerifiedCorrection
