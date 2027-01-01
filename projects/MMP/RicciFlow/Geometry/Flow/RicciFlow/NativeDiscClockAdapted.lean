/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDiscClockInitial

/-! # The adapted density in physical and chart coordinates -/
noncomputable section
open Set Filter MeasureTheory ContinuousAlternatingMap Manifold Bundle
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.ComplexDifferential
open DifferentialGeometry.ComplexDifferential.ClosedForm
open DifferentialGeometry.ComplexDifferential.Kahler
open DifferentialGeometry.ComplexDifferential.Semipositive
open DifferentialGeometry.ComplexDifferential.DivisorNormal
open DifferentialGeometry.ComplexDifferential.CoordinateLog
open DifferentialGeometry.ComplexDifferential.CoordinateCrossing
open ComplexManifold ComplexManifold.PotentialCurrent
open ComplexManifold.PotentialCurrent.PositivityStokes
namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
attribute [local instance] ComplexManifold.realIsManifold
attribute [local instance] DifferentialGeometry.normedAddCommGroupTangentSpace
  DifferentialGeometry.normedSpaceTangentSpace
local notation "II" => 𝓘(ℝ, E)
variable [T2Space M] [SigmaCompactSpace M]
open DifferentialGeometry.Integral.Measure DifferentialGeometry.Geometry.Connection

open DifferentialGeometry.Geometry.Curvature

open FCapacityPotentialRicciFlow FCapacityPotentialRicciFlowProof

/-- Use one and the same positive multiplier of a fixed metric
volume on the chart target as in the intrinsic equation. -/
def nativeDiscClockAdaptedContract (h : SmoothRiemannianMetric II M) : Prop :=
  ∀ (W : M → ℝ) (g : SmoothRiemannianMetric II M) (v : M → ℝ),
    (∀ x, 0 < W x) →
    let L := fun x z => logDensityE h x z + Real.log (W ((extChartAt II x).symm z))
    (∀ x, v x = 2 * Real.log (riemannianVolumeDensity h g x / W x)) ↔
    ∀ x, ∀ z ∈ (extChartAt II x).target, v ((extChartAt II x).symm z) =
      2 * (logDensityE g x z - L x z)

/-- The metric quotient uses the same chart at numerator and
denominator. The fixed multiplier occurs exactly once. -/
theorem native_disc_clock_adapted (h : SmoothRiemannianMetric II M) :
    nativeDiscClockAdaptedContract h := by
  intro W g v hp L
  have eq (x) (z) (hz : z ∈ (extChartAt II x).target) :
      let y := (extChartAt II x).symm z
      2 * Real.log (riemannianVolumeDensity h g y / W y) =
        2 * (logDensityE g x z - L x z) := by
    intro y
    have hy : y ∈ (chartAt E x).source := by
      simpa only [extChartAt_source] using (extChartAt II x).map_target hz
    rw [Real.log_div (riemannianVolumeDensity_pos h g y).ne' (hp y).ne',
      metricDensityRatioPOUContract E M h g y, metricDensityRatio_eq_chart _ _ x hy,
      Real.log_div (chartDensity_pos g x hy).ne' (chartDensity_pos h x hy).ne', sub_sub]
    rfl
  constructor
  · exact fun hv x z hz => (hv _).trans (eq x z hz)
  intro hv x
  have hx := mem_extChartAt_target (I := II) x
  simpa only [(extChartAt II x).left_inv (mem_extChartAt_source x)] using
    (hv x _ hx).trans (eq x _ hx).symm

end DifferentialGeometry.PDE.RicciFlow
end
