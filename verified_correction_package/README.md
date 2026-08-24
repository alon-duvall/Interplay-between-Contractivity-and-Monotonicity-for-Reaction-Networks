# Verified correction package

This folder contains a self-contained organizational snapshot of the corrected
paper and its Lean verification.

- `paper/` contains the corrected TeX source and compiled PDF.
- `claims/` contains one descriptively named subfolder for each theorem,
  proposition, or independently used mathematical claim in the paper.
- `source_snapshot/` contains a snapshot of every edited Lean source file and
  the project configuration used for the successful build.

Each claim folder has a `Main.lean` entry file. Run any entry from the
repository root with:

```sh
lake env lean verified_correction_package/claims/<folder>/Main.lean
```

The entry files restate the relevant result as an `example` and print its axiom
dependencies. The only dependencies reported are Lean's standard foundational
axioms: `propext`, `Classical.choice`, and `Quot.sound`.

## Claim folders

1. `01_structural_network_properties`
2. `02_admissible_mass_action_kinetics`
3. `03_exact_compatibility_class`
4. `04_relative_interior_family`
5. `05_continuum_of_equilibria`
6. `06_boundary_face_confinement`
7. `07_two_distinct_equilibria`
8. `08_failure_of_weak_contractivity`
9. `09_complete_counterexample`
10. `10_original_main_theorem_refuted`
11. `11_strong_order_improvement_contracts`
