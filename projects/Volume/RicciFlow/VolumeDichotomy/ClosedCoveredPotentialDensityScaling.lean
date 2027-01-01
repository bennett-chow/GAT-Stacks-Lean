/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedCoveredSpacetimeDistinguishedPotential

/-! # Exact density scaling from the calibrated potential on the native spacetime -/
noncomputable section
open Set RicciFlow.Geometry Bamler Bamler.MetricFlow Bamler.MetricFlow.SmoothConvergence
open scoped NNReal
universe u
namespace RicciFlow.VolumeDichotomy

/-- Between two actual covered points with equal calibrated potential, the change
of the distinguished density exactly cancels the spatial homothety's Jacobian. -/
theorem actual_covered_density_scaling_of_equal_potential
    {I : Set ℝ} (S : MetricFlowPair.{u} I) (ord : S.times.OrdConnected)
    {H : ℝ≥0} (conc : S.flow.IsHConcentrated H) (past : S.times ⊆ Iio (0 : ℝ))
    (A : Set S.flow.RegularChart) (n : ℕ) (W : ℝ) (x y : CoveredRegularSpacetime S.flow A n)
    {c : ℝ} (hc : 0 < c)
    (scale : c ^ 2 = (0 - CoveredSpacetime.clock y) / (0 - CoveredSpacetime.clock x))
    (eq : coveredDistinguishedPotential S ord A n W x =
      coveredDistinguishedPotential S ord A n W y) :
    nonterminalDensity ord S.conjugate (CoveredRegularSpacetime.nativePoint x).val =
      c ^ n * nonterminalDensity ord S.conjugate (CoveredRegularSpacetime.nativePoint y).val := by
  let k (p : CoveredRegularSpacetime S.flow A n) :=
    nonterminalDensity ord S.conjugate (CoveredRegularSpacetime.nativePoint p).val
  let age (p : CoveredRegularSpacetime S.flow A n) := 0 - CoveredSpacetime.clock p
  have pos := (covered_distinguished_density_positive_and_joint_smooth S ord A n conc).1
  have px : 0 < age x := sub_pos.mpr (past (interior_subset x.property.1))
  have ax : 0 < 4 * Real.pi * age x := mul_pos (mul_pos (by norm_num) Real.pi_pos) px
  have base : 4 * Real.pi * age y = c ^ 2 * (4 * Real.pi * age x) := by
    change c ^ 2 = age y / age x at scale
    rw [← (eq_div_iff px.ne').mp scale]
    ring
  change -Real.log (k x) - (n : ℝ)/2 * Real.log (4 * Real.pi * age x) - W =
    -Real.log (k y) - (n : ℝ)/2 * Real.log (4 * Real.pi * age y) - W at eq
  rw [base,Real.log_mul (pow_pos hc 2).ne' ax.ne', Real.log_pow] at eq
  apply Real.log_injOn_pos (pos x) (mul_pos (pow_pos hc n) (pos y))
  change Real.log (k x) = Real.log (c ^ n * k y)
  rw [Real.log_mul (pow_pos hc n).ne' (pos y).ne',Real.log_pow]
  push_cast at eq
  linarith

end RicciFlow.VolumeDichotomy
