/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ScalarRelativeTimeDerivative
import RicciFlow.Bamler.Spacetime.RegularPartSpacetime
import RicciFlow.Bamler.MetricFlow.StdParabolicEstimatesRegularChart

/-! Scalar evolution on genuine interior regular-chart times. -/
noncomputable section
open Set Filter Bamler Bamler.MetricFlow DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Geometry
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- Relative zeroth and second derivative bounds control the actual fixed-point
scalar time derivative on each regular chart of an ancient flow. -/
theorem regularChart_abs_scalar_time_deriv_le_relative
    {h : ℝ} {F : MetricFlow (Iio h)} (φ : F.RegularChart)
    {t C₀ C₂ : ℝ} (ht : t ∈ φ.openTimes) (x : φ.Carrier)
    (hzero : curvDerivNorm 0 (φ.metric t) x ≤ C₀ * metricScalarAt (φ.metric t) x)
    (hsecond : curvDerivNorm 2 (φ.metric t) x ≤ C₂ * (metricScalarAt (φ.metric t) x) ^ 2) :
    |deriv (fun s => metricScalarAt (φ.metric s) x) t| ≤
      ((φ.dim : ℝ) ^ 6 * C₂ + 2 * (φ.dim : ℝ) ^ 4 * C₀ ^ 2) *
        (metricScalarAt (φ.metric t) x) ^ 2 := by
  have hth : t < h := φ.times_subset ht.1
  have hn := ht.2
  rw [nhdsWithin_eq_nhds.mpr (isOpen_Iio.mem_nhds hth)] at hn
  obtain ⟨a,b,hab,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  let c := (a+t)/2
  let d := (t+b)/2
  have hct : c < t := by dsimp [c]; linarith [hab.1]
  have htd : t < d := by dsimp [d]; linarith [hab.2]
  have hc : c ∈ φ.times := hsub
    ⟨by dsimp [c]; linarith [hab.1],by dsimp [c]; linarith [hab.1,hab.2]⟩
  have hd : d ∈ φ.times := hsub
    ⟨by dsimp [d]; linarith [hab.1,hab.2],by dsimp [d]; linarith [hab.2]⟩
  have hcd := hct.trans htd
  have hb := abs_scalar_time_deriv_le_relative_curvature
    (toSolutionOn φ.metric (RealTimeInterval.closed c d hcd.le))
    (φ.isSolutionOn_closed hc hd hcd) (show t ∈ Ioo c d from ⟨hct,htd⟩) x hzero hsecond
  change |deriv (fun s => metricScalarAt (φ.metric s) x) t| ≤
    ((Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)) : ℝ) ^ 6 * C₂ +
      2 * (Module.finrank ℝ (EuclideanSpace ℝ (Fin φ.dim)) : ℝ) ^ 4 * C₀ ^ 2) *
        (metricScalarAt (φ.metric t) x) ^ 2 at hb
  simpa only [finrank_euclideanSpace_fin] using hb

end RicciFlow.VolumeDichotomy
