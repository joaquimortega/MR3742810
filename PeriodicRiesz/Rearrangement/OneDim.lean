/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import PeriodicRiesz.Defs

/-!
# Riesz's rearrangement inequality on the line, for an interval

For sets `A`, `B` of finite measure of `ℝ` and the kernel `𝟙_{|x - y| < c}`, the double integral
does not decrease when `A` and `B` are replaced by the centred intervals with the same measure.
-/

public section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal Real

namespace PeriodicRiesz

/-- **Riesz's inequality in dimension one**, for the indicator of an interval. -/
theorem riesz_interval {A B : Set ℝ} (hA : MeasurableSet A) (hB : MeasurableSet B) (c : ℝ) :
    ∫⁻ x in A, volume (B ∩ ball x c) ≤
      ∫⁻ x in eball (0 : ℝ) (volume A / 2), volume (eball (0 : ℝ) (volume B / 2) ∩ ball x c) := by
  sorry

end PeriodicRiesz
