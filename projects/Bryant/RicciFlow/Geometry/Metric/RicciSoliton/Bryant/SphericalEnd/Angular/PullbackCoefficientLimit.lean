/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Angular.PullbackJets
import RicciFlow.Analysis.Calculus.BilinearConvergence
import DifferentialGeometry.Geometry.Exponential.NormalCoordinates.Frame

/-! # Bilinear coefficient convergence in fixed Euclidean parametrizations -/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open scoped ContDiff Manifold Topology
namespace DifferentialGeometry.CheegerGromovCompactness
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]

/-- Intrinsic metric convergence under a fixed smooth Euclidean parametrization
gives convergence of the full operator-valued metric coefficient, in all jets. -/
theorem MetricCInfConvergenceOnCompacts.pullback_coefficients
    {G : ℕ → SmoothRiemannianMetric I M} {g R : SmoothRiemannianMetric I M}
    (hc : MetricCInfConvergenceOnCompacts G g R) {U : Set V} (hU : IsOpen U)
    {φ : V → M} (hφ : ContMDiffOn 𝓘(ℝ, V) I ∞ φ U) :
    MapCInfConvergenceOnCompacts U (fun n => pullbackMetricCoefficients (G n) φ)
      (pullbackMetricCoefficients g φ) := by
  apply RicciFlow.Analysis.mapCInf_bilinear_of_basis_entries (Module.finBasis ℝ V) hU
  · exact fun n => contDiffOn_pullback_metric_coefficients (G n) hU hφ
  · exact contDiffOn_pullback_metric_coefficients g hU hφ
  · exact fun i j => hc.pullback_eval hU hφ _ _

end DifferentialGeometry.CheegerGromovCompactness
