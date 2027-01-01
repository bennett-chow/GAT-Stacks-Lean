/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularConvergence.ManifoldAlignment

/-! Common smooth parameter disks for a finite region of a pointed metric limit. -/
noncomputable section
open Manifold Metric Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.HarmonicRadius
variable {n : ℕ}
local notation "E" => Coordinates n
variable (J N : Type*) [MetricSpace N] [ChartedSpace (Coordinates n) N] [IsManifold (𝓡 n) ∞ N]
variable (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Coordinates n) (M i)]
  [∀ i, IsManifold (𝓡 n) ∞ (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))

/-- Each limiting chart and the corresponding approximating charts share their parameters.
The cross-distance condition compares two independently chosen charts. -/
structure RegularChartFamily where
  radius : J → ℝ
  outer : J → ℝ
  middle : J → ℝ
  inner : J → ℝ
  inner_pos : ∀ j, 0 < inner j
  inner_lt : ∀ j, inner j < middle j
  middle_lt : ∀ j, middle j < outer j
  outer_le : ∀ j, outer j ≤ radius j
  center : J → ∀ i, M i
  chart : J → ∀ i, OpenPartialHomeomorph E (M i)
  harmonic : ∀ j i, IsEllipticChart (g i) (1/2) 2 (center j i) (radius j) (chart j i)
  model : J → OpenPartialHomeomorph E N
  source_eq : ∀ j, (model j).source = ball 0 (outer j)
  smooth : ∀ j, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (model j) (model j).source
  smooth_inverse : ∀ j, ContMDiffOn (𝓡 n) (𝓡 n) ∞ (model j).symm (model j).target
  cross : ∀ j k, ∀ ε > 0, ∀ᶠ i in atTop,
    ∀ x ∈ closedBall (0 : E) (middle j), ∀ y ∈ closedBall (0 : E) (middle k),
      |(riemannianEDistOf (g i) (chart j i x) (chart k i y)).toReal -
        dist (model j x) (model k y)| < ε

end DifferentialGeometry.HarmonicRadius
