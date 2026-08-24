# Formalization of the interplay paper

The paper's main claim is formalized as `MainTheoremClaim` in
`InterplayPaperLean/MainTheorem.lean`. Its negation is proved in
`InterplayPaperLean/MainTheoremCounterexample.lean`.

## Verification status

The stated theorem is **formally refuted**. The checked counterexample is the
two-reaction irreversible network

```text
A + X -> B
B + Y -> A
```

Its RI graph is strongly connected, it is non-catalytic, and its
stoichiometric matrix belongs to `Sᵗ` (take `P = I` and `D = I`). For the
admissible kinetics `R₁ = A*X` and `R₂ = B*Y`, the relative interior of the
class through `(0,0,1,1)` contains a continuum of equilibria
`(0,0,1-t,1-t)` for `t < 1`. Two distinct constant trajectories therefore
contradict the strict decrease required by weak contractivity.

For verification, run:

```sh
lake build
rg -n '\bsorry\b|\badmit\b' InterplayPaperLean
```

Both commands must succeed (the second with no matches). The theorem
`not_mainTheoremClaim` is the final checked refutation.

## Corrected paper

`interplay_paper.tex` is a self-contained corrected manuscript. It replaces
the false structural theorem with the formally verified counterexample and
states the monotonicity-to-contractivity result with the stronger hypotheses
used by its Lean proof. Every mathematical assertion in this corrected paper
is indexed by `InterplayPaperLean/CorrectedPaper.lean`. The supplied long draft is preserved as
`interplay_paper_withdrawn_draft.tex`; conclusions in that draft that depend on
the refuted theorem are withdrawn.

## GitHub configuration

To set up your new GitHub repository, follow these steps:

* Under your repository name, click **Settings**.
* In the **Actions** section of the sidebar, click "General".
* Check the box **Allow GitHub Actions to create and approve pull requests**.
* Click the **Pages** section of the settings sidebar.
* In the **Source** dropdown menu, select "GitHub Actions".

After following the steps above, you can remove this section from the README file.
