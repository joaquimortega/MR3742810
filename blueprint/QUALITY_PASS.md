# Quality pass (Tau Ceti filters)

Pass of 24 December 2026 on the finished modules (tags `proved` and `quality-base`), with the guide `GUIDE_quality.md`: four agents on disjoint groups of modules (determinantal processes and energies; periodic Riesz potential; rearrangement and Bessel integrals; energy of the ball and upper bound), then the duplicates across groups by the coordinator, and the checks below on the merged tree.

Mechanical checks on the final tree:

* No `sorry`, `admit`, `axiom`, `native_decide`, `set_option`, `nolint` or `maxHeartbeats` in `PeriodicRiesz/`.
* The 61 theorems of `comparator/challenge.json` depend only on `propext`, `Classical.choice` and `Quot.sound`.
* The library builds without warnings with the Mathlib standard linter set.
* `#lint in PeriodicRiesz` (14 linters): 0 errors in 388 declarations, plus 233 automatically generated ones.
* `scripts/long_proofs.py 60` lists 16 declarations, of 61 to 77 lines.
* `scripts/check_binders.py PeriodicRiesz`: no binder to review. `NatBinders` on the main theorems: all the variables in `ℕ` are dimensions, numbers of points, indices of sequences, or the integer parameter `N` of the examples of Section 1.2.2.
* `scripts/check_statements.py`, public statements changed after the reviews: `sum_pair_maximal_iff`, `sum_periodicRiesz_division_points` and `abs_realBesselJ_natCast_le_one` lost hypotheses that were not used. The docstring of `epsteinZeta_pos_of_short_vector` changed.
* `lake comparator` accepts the 61 theorems in one run (`comparator/last_run.log`).

What changed:

- **Q1, library duplicates.** Replaced by library lemmas: the norm in `L²` as an integral, the independence of two coordinates of a product measure, the integrability of Gaussian functions with a linear term, balls determined by their volume, one of the layer cake formulas, and the uniqueness of the Fourier coefficients of a continuous periodic function. `exact?` was used on 31 statements; 12 searches timed out, so for these the absence from the library is not established. The other general lemmas were searched by name or not at all.
- **Q2, project duplicates.** One version each of: the periodicity of the characters of the dual lattice, `sphereArea_pos`, `contEnergy_dualMeasure`, the duplication formula at half integers, the measure of the intersection with a ball as a function of the centre, the lattice sums of Gaussian functions, the constant of the mean energy (`meanConst_eq_div`). Kept: the Fourier transform of a Gaussian function in `Potential/Fourier` and in `Special/BallEnergy`; both are short consequences of theorems of Mathlib, in different forms.
- **Q3, hypotheses and imports.** The hypotheses named above; instances not used are omitted. Some unused imports were removed; not every import was tested.
- **Q4, proofs.** The 16 proofs of more than 80 lines were divided into named steps. `Potential/Basic` was divided into `Sums`, `Poisson` and `Regularity`.
- **Q5, names and docstrings.** The module docstrings say what is proved, how, and where it is in the paper.
- **Q6, blueprint.** Sections "Implementation notes" in the documents M01–M08.

## Second round, 25 December 2026: the asymptotic formula (2)

Five new modules, `Potential/Rescaling`, `Energy/Stability`, `Energy/Tiling`, `Energy/StabilityLimit` and `Energy/SecondOrder` (document `M09`). The numbers of the first part are those of the first round; the comparator list has now 63 theorems.

* In `UpperBound.lean` four auxiliary lemmas are now public, `exists_energy_division_points` says also that the points represent the classes of `m⁻¹Λ/Λ`, and the four conditional theorems are called `HasSecondOrderTerm.*`.
* Same checks as in the first round: no `sorry`, only the three standard axioms, no linter warnings, `#lint`, `NatBinders`, comparator. The longest new proof was divided. There was no systematic search for library duplicates of the new lemmas.
