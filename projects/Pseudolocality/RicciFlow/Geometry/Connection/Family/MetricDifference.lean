/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.Family.ContinuousDifference
import RicciFlow.Geometry.Metric.Family.EndpointRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.StandardSolution.EndpointChartCurvature

/-! # Continuous connection differences for smooth metric families -/
set_option autoImplicit false
noncomputable section
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
open Set Filter Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Tensor.Coordinates
open DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff Topology
namespace RicciFlow.Geometry.Connection
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- Local smooth metric extensions give continuous chart Christoffel coefficients. -/
theorem continuousOn_chartChristoffel_of_locally_smooth_metric
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J) (hJ : UniqueDiffOn ℝ J)
    (x : M) (i j k : Fin (Module.finrank ℝ E)) :
    ContinuousOn (fun t => chartChristoffel (g t) x i j k (extChartAt I x x)) J := by
  have hgram : ∀ (x₀ : M) (a b : Fin (Module.finrank ℝ E)),
      ContMDiffOn (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ) ∞
        (fun p : ℝ × M => chartGramMatrix (g p.1) x₀ p.2 a b)
        (J ×ˢ (trivializationAt E (TangentSpace I) x₀).baseSet) :=
    chartGramMatrix_joint_contMDiffOn (I := I) (IP := 𝓘(ℝ, ℝ)) (n := ⊤) g J
      (hg.contMDiffOn (I := I))
  have hh : ContinuousOn
      (fun p : ℝ × E => chartChristoffel (g p.1) x i j k p.2)
      (J ×ˢ interior (extChartAt I x).target) :=
    (chartChristoffel_contDiffOn (I := I) g J hJ hgram x i j k).continuousOn
  have hx : extChartAt I x x ∈ interior (extChartAt I x).target :=
    chartLeviCivitaGoodSet_extChartAt_mem_interior (self_mem_chartLeviCivitaGoodSet (I := I) x)
  have hc : ContinuousOn (fun t : ℝ => (t, extChartAt I x x)) J :=
    (continuous_id.prodMk continuous_const).continuousOn
  exact hh.comp (f := fun t : ℝ => (t, extChartAt I x x)) hc (fun _ hs => ⟨hs, hx⟩)

/-- Local smooth metric extensions give continuity of the actual connection
 difference on the stated time set, including its endpoints. -/
theorem continuousOn_connection_difference_of_locally_smooth_metric
    {g : ℝ → SmoothRiemannianMetric I M} {J : Set ℝ}
    (hg : RicciFlow.Geometry.Metric.Family.LocallySmoothOn g J) (hJ : UniqueDiffOn ℝ J)
    (g₀ : SmoothRiemannianMetric I M) (x : M) (u w : TangentSpace I x) :
    ContinuousOn (fun t => CovariantDerivative.difference
      (LeviCivita (g t)) (LeviCivita g₀) x u w) J :=
  continuousOn_connection_difference_of_chartChristoffel (I := I) g g₀ x
    (continuousOn_chartChristoffel_of_locally_smooth_metric hg hJ x) u w

end RicciFlow.Geometry.Connection
