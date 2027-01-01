/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.Stratification.DimensionOne.UniformInterval
import RicciFlow.CheegerNaber2015.Stratification.DimensionOne.IntervalCone
import RicciFlow.CheegerNaber2015.Stratification.VolumeConeHypothesis

/-! The one-dimensional endpoint of centered cone rigidity. -/
noncomputable section
open Set Manifold Metric MeasureTheory
open scoped ENNReal NNReal ContDiff Manifold
universe u
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure

/-- Unit-ball noncollapse in dimension one gives an exact interval chart at every center
below a uniform positive scale, and therefore gives the centered volume-cone principle. -/
theorem hasVolumeConeRigidity_one {v : ℝ} (hv : 0 < v) : HasVolumeConeRigidity.{u} 1 v := by
  intro ε hε
  let L := v / euclideanUnitBallVolume 1
  have hL : 0 < L := div_pos hv (euclideanUnitBallVolume_pos _)
  refine ⟨1, 1, L/8, le_rfl, zero_lt_one, by positivity, ?_⟩
  intro M tm cm sm t2 tt sc co g hg hRic
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro p hnc x _ s hs hst _
  obtain ⟨a, e, he⟩ := exists_interval_isometry_of_volume g hg (by simpa using hRic) p hnc x
    (r := (s : ℝ)) s.property (by change 4 * (s : ℝ) < L; linarith)
  let : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 1) M
  let : PseudoMetricSpace M := g.toPseudoMetricSpace
  let : MetricSpace M := .ofT0PseudoMetricSpace M
  exact hasBasedConeChart_of_interval hε.le e he

end DifferentialGeometry
