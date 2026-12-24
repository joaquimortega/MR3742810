/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Potential.Sums
public import PeriodicRiesz.Potential.Poisson
public import PeriodicRiesz.Potential.Regularity

/-!
# The periodic Riesz potential

Section 1.1 of J. Marzo, J. Ortega-Cerdà, *Expected Riesz energy of some determinantal processes on
flat tori*, Constr. Approx. 47 (2018), 75–88. This file only gathers:

* `PeriodicRiesz.Potential.Sums`: convergence of the sums in (1) and of `ζ_Λ(s; x)`, holomorphy in
  `s`, and the splitting of `r^{-s}` at `t = 1`;
* `PeriodicRiesz.Potential.Poisson`: Poisson summation for the Gaussian and the relation
  `F_{s,Λ}(x) = ζ_Λ(s; x) + 2π^{d/2} |Λ|⁻¹ / (Γ(s/2) (d - s))`;
* `PeriodicRiesz.Potential.Regularity`: periodicity, continuity, and the behaviour of `F_{s,Λ}` at
  the points of the lattice.
-/
