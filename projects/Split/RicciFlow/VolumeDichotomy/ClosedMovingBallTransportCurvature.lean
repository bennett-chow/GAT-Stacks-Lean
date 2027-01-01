/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.ClosedMovingBallChartDomains
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.PartialDiffeomorph

/-! # Actual source curvature on the all-time agreement region -/
noncomputable section
open Set DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
variable {E M N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N] [T2Space M] [T2Space N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [ConnectedSpace M]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}

/-- The extension's curvature norms equal those of the genuine rescaled closed
source wherever the actual all-time metric agreement holds. -/
theorem closedChartAgreement_curvature_norm
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (n j k : ℕ) (s : ℝ) {x : M} (hx : x ∈ W.closedChartAgreement n j) :
    curvDerivNorm k (W.metricExtension n j s) x =
      curvDerivNorm k (W.closedComparisonMetric n j s)
        (W.commonMaps ((W.tail n).offset + j) x) := by
  let U := W.closedChartAgreement n j
  have h := curvDerivNorm_eq_of_partialDiffeomorph_restriction
    (W.commonMaps ((W.tail n).offset + j)) U (W.closedChartAgreement_subset n j)
    ((W.metricExtension n j s).restrictOpen U) (W.closedComparisonMetric n j s)
    (fun y v w => W.closedChartAgreement_metric n j y.property s v w) k ⟨x, hx⟩
  rw [curvDerivNorm_restrictOpen] at h
  exact h

end RicciFlow.VolumeDichotomy.CandidateCanonicalLimitWitness
