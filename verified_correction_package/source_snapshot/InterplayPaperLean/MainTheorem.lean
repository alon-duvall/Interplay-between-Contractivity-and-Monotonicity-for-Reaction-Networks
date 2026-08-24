import InterplayPaperLean.MainTheoremStatement.MatrixClasses
import InterplayPaperLean.MainTheoremStatement.RIGraph
import InterplayPaperLean.MainTheoremStatement.WeakContractivity

/-! # Main theorem

This is the canonical statement of Theorem 1 from `interplay_paper.tex`.
-/

namespace InterplayPaperLean

/-- **The claim made by the paper's Theorem 1.**

It is packaged as a proposition, rather than declared as a theorem, because
`MainTheoremCounterexample.lean` proves its negation.
-/
def MainTheoremClaim : Prop :=
  ∀ {species reactions intermediate : ℕ}
    (network : ReactionNetwork species reactions)
    (P : Matrix (Fin species) (Fin intermediate) ℝ)
    (N : Matrix (Fin intermediate) (Fin reactions) ℝ)
    (D : Matrix (Fin reactions) (Fin reactions) ℝ),
    network.IsNonCatalytic →
    network.stoichiometricMatrix = P * N * D →
    InP P → InN N → InD D →
    network.IsRIGraphStronglyConnected →
    IsWeaklyContractive network

end InterplayPaperLean
