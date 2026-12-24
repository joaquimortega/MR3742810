import PeriodicRiesz.UpperBound
open MeasureTheory Metric Set Filter Module Topology Asymptotics
open scoped ENNReal Real
namespace PeriodicRiesz
variable {d : ℕ} {s : ℝ}
-- corollary C_{s,d} < 0
example (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d) {C : ℝ}
    (hC : HasSecondOrderTerm (latticeOf b) s C) : C < 0 :=
  (secondOrderTerm_le_constA b hs hsd hC).trans_lt (constA_neg hs hsd)
-- Section 2.1 for every bounded measurable D, without the hypothesis on the boundary
example (b : Basis (Fin d) ℝ (Euc d)) (hs : 0 < s) (hsd : s < d)
    {C : ℝ} (hC : HasSecondOrderTerm (latticeOf b) s C) {D : Set (Euc d)} (hD : MeasurableSet D)
    (hDb : Bornology.IsBounded D)
    (hv : ZLattice.covolume (latticeOf b) * volume.real D = 1) :
    C ≤ -(π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
        (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b) ^ (1 - s / d)) *
        contEnergy (dualMeasure (latticeOf b)) D (d - s)) := by
  have hcov := ZLattice.covolume_pos (latticeOf b)
  have hds : (0 : ℝ) < d - s := by linarith
  obtain ⟨h1, h2⟩ := proposition3 (latticeOf b) hs hsd rfl
  rw [integral_realBesselJ_sq hs hsd] at h2
  have hvol : volume (ball (0 : Euc d)
      ((d * (ZLattice.covolume (latticeOf b))⁻¹ / sphereArea d) ^ (1 / (d : ℝ)))) = volume D := by
    rw [← ENNReal.toReal_eq_toReal_iff' measure_ball_lt_top.ne hDb.measure_lt_top.ne]
    have h1' : volume.real (ball (0 : Euc d)
      ((d * (ZLattice.covolume (latticeOf b))⁻¹ / sphereArea d) ^ (1 / (d : ℝ)))) = volume.real D :=
      mul_right_cancel₀ hcov.ne' (by rw [h1, mul_comm, hv])
    exact h1'
  have h3 := contEnergy_le_ball hD hDb hvol hds (by linarith) (latticeOf b)
  have h4 : C ≤ constA d s := secondOrderTerm_le_constA b hs hsd hC
  have hk : 0 ≤ π ^ (s - (d : ℝ) / 2) * Real.Gamma ((d - s) / 2) /
        (Real.Gamma (s / 2) * ZLattice.covolume (latticeOf b) ^ (1 - s / d)) := by
    have := Real.Gamma_pos_of_pos (half_pos hds)
    have := Real.Gamma_pos_of_pos (half_pos hs)
    positivity
  rw [constA, ← h2] at h4
  have := mul_le_mul_of_nonneg_left h3 hk
  linarith
set_option pp.coercions.types true in
#check @minEnergy_div_mono
#print axioms secondOrderTerm_le_constA
