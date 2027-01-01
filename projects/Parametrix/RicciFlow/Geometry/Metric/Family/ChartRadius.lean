/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.Family.NormalChartTube
import RicciFlow.Geometry.Metric.Family.ModelChange
import RicciFlow.Topology.FiberBundle.Hausdorff

/-!
# Uniform metric ball radii inside a prescribed preferred chart

The compact time set includes its boundary. Actual metric balls are retained
under a linear change of model, so the original norm need not be Euclidean.
-/

set_option autoImplicit false
noncomputable section
open Set Bundle Manifold ChartedSpace
open scoped ContDiff Topology Manifold
open DifferentialGeometry DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
namespace RicciFlow.Geometry.Metric
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace

private theorem exists_uniform_chart_ball_radius_innerProduct
    {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {O S : Set ℝ} (hO : IsOpen O)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O ×ˢ univ))
    (hS : IsCompact S) (hSO : S ⊆ O) (α : M) {D : Set M} (hD : IsCompact D)
    (hDα : D ⊆ (extChartAt I α).source) :
    ∃ r > 0, ∀ t ∈ S, ∀ y ∈ D,
      riemannianBallOf (g t) y r ⊆ (extChartAt I α).source := by
  let : T2Space (TangentBundle I M) := FiberBundle.totalSpace_t2Space
  let b := stdOrthonormalBasis ℝ E
  obtain ⟨he, horth⟩ := contMDiffOn_coordinateMetricFrame g α hO hg
  have hDchart : D ⊆ (chartAt H α).source := by
    simpa only [extChartAt_source] using hDα
  obtain ⟨V, _, hCV, _, r, hr, _, _, _, _, _, _, _, hb⟩ :=
    exists_uniform_normal_density_of_frame_with_image_subset b g hO
      (fun t _ => RiemannianMetricComplete.of_compact (g t)) hg
      (hO.prod (chartAt H α).open_source) (fun _ hp => ⟨hp.1, mem_univ _⟩)
      (coordinateMetricFrame g α) he horth (hS.prod hD)
      (fun _ hp => ⟨hSO hp.1, hDchart hp.2⟩) (chartAt H α).open_source
      (fun _ hp => hDchart hp.2)
  refine ⟨r, hr, fun t ht y hy => ?_⟩
  simpa only [extChartAt_source] using hb (t, y) (hCV ⟨ht, hy⟩)

/-- Actual balls centered on a compact set inside a prescribed chart stay
in that chart at one common positive radius for a compact smooth metric family.
No connectedness or inner-product assumption on the original model is required. -/
theorem exists_uniform_chart_ball_radius
    {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)] [TopologicalSpace H]
    {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M] [CompactSpace M]
    (g : ℝ → SmoothRiemannianMetric I M) {O S : Set ℝ} (hO : IsOpen O)
    (hg : ContMDiffOn (𝓘(ℝ, ℝ).prod I) (I.prod 𝓘(ℝ, E →L[ℝ] E →L[ℝ] ℝ)) ∞
      (fun p : ℝ × M => (⟨p.2, (g p.1).inner p.2⟩ : TotalSpace (E →L[ℝ] E →L[ℝ] ℝ)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ))) (O ×ˢ univ))
    (hS : IsCompact S) (hSO : S ⊆ O) (α : M) {D : Set M} (hD : IsCompact D)
    (hDα : D ⊆ (extChartAt I α).source) :
    ∃ r > 0, ∀ t ∈ S, ∀ y ∈ D,
      riemannianBallOf (g t) y r ⊆ (extChartAt I α).source := by
  let F := EuclideanSpace ℝ (Fin (Module.finrank ℝ E))
  have hdim : Module.finrank ℝ E = Module.finrank ℝ F := by simp [F]
  let e : E ≃L[ℝ] F := (LinearEquiv.ofFinrankEq E F hdim).toContinuousLinearEquiv
  let J := I.transContinuousLinearEquiv e
  let : J.Boundaryless := boundaryless_modelChange e
  let : NeZero (Module.finrank ℝ F) := ⟨by rw [← hdim]; exact NeZero.ne _⟩
  let G := fun t => modelChangeMetric e (g t)
  have hDJ : D ⊆ (extChartAt J α).source := by
    simpa only [extChartAt_source] using hDα
  obtain ⟨r, hr, hb⟩ := exists_uniform_chart_ball_radius_innerProduct G hO
    (modelChangeMetric_contMDiffOn e g O hg) hS hSO α hD hDJ
  refine ⟨r, hr, fun t ht y hy => ?_⟩
  simpa only [riemannianBallOf, G, modelChangeMetric_edist, extChartAt_source] using hb t ht y hy

end RicciFlow.Geometry.Metric
