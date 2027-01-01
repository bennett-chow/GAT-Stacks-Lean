/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.EffectiveRegularity.LowDimension.IsometricChart
import RicciFlow.CheegerNaber2015.Stratification.DimensionOne.UniformInterval

/-! Genuine harmonic coordinates on every unit-volume-noncollapsed complete one-manifold. -/
noncomputable section
open Manifold Set Filter Metric MeasureTheory
open scoped Topology Manifold ContDiff ENNReal
namespace DifferentialGeometry
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison Integral.Measure
local notation "E₁" => EuclideanSpace ℝ (Fin 1)

theorem hasEllipticChart_of_line_volume {M : Type*} [TopologicalSpace M] [ChartedSpace E₁ M]
    [IsManifold (𝓡 1) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 1) M)]
    [SigmaCompactSpace M] [ConnectedSpace M] (g : SmoothRiemannianMetric (𝓡 1) M)
    (hg : RiemannianMetricComplete g) (hRic : RicciBoundedBelow g 0) (p x : M) {v r : ℝ}
    (hr : 0 < r) (hrv : 4 * r < v / euclideanUnitBallVolume 1) :
    letI : MeasurableSpace M := borel M
    letI : BorelSpace M := ⟨rfl⟩
    v ≤ (riemannianVolumeMeasure (𝓡 1) M g).real (riemannianBallOf g p 1) →
    HasEllipticChart g (1 / 2) 2 x r := by
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hv
  let : NeZero (Module.finrank ℝ E₁) := ⟨by simp⟩
  let := Manifold.metrizableSpace (𝓡 1) M
  let := g.toPseudoMetricSpace
  let := MetricSpace.ofT0PseudoMetricSpace M
  obtain ⟨a, e, he⟩ := exists_interval_isometry_of_volume g hg hRic p hv x hr.le hrv
  let f (z : E₁) := z 0 + a
  have hf : Isometry f := Isometry.of_dist_eq (fun z w => by
    rw [EuclideanSpace.dist_eq]
    simp [f, Real.sqrt_sq dist_nonneg])
  have hf0 : f 0 = a := by simp [f]
  let F (z : closedBall (0 : E₁) r) : M := e ⟨f z, by
    rw [mem_closedBall, ← hf0, hf.dist_eq]; exact z.property⟩
  have hF : Isometry F := by
    intro z w
    exact (e.isometry.edist_eq _ _).trans (hf.edist_eq _ _)
  obtain ⟨φ, hφ, Hφ⟩ := exists_manifold_chart_of_injective_closedBall_map hr.le F
    hF.continuous hF.injective
  have hh := isEllipticChart_of_euclidean_distance g hr φ hφ (by
    intro z hz w hw
    rw [hφ] at hz hw
    let z' : closedBall (0 : E₁) r := ⟨z, ball_subset_closedBall hz⟩
    let w' : closedBall (0 : E₁) r := ⟨w, ball_subset_closedBall hw⟩
    rw [Hφ z' hz, Hφ w' hw]
    exact hF.edist_eq z' w')
  have hbase : φ 0 = x := by
    let o : closedBall (0 : E₁) r := ⟨0, mem_closedBall_self hr.le⟩
    rw [Hφ o (mem_ball_self hr)]
    exact (congrArg (fun t => (e t : M)) (Subtype.ext hf0)).trans he
  exact ⟨φ, hbase ▸ hh⟩

end DifferentialGeometry
