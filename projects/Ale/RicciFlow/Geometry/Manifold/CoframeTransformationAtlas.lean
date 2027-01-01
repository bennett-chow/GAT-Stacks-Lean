/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Manifold.CoframeTransformationTransition
import RicciFlow.Geometry.Manifold.ChartedSpaceCoreSmooth

/-! # The actual smooth atlas on a coframe transformation group -/

noncomputable section
open Set Filter Metric Manifold
open scoped Topology ContDiff Manifold
namespace LocalCoframe
variable {R Q E F H M ι : Type*}
  [NormedAddCommGroup R] [NormedSpace ℝ R]
  [NormedAddCommGroup Q] [NormedSpace ℝ Q] [FiniteDimensional ℝ Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  [TopologicalSpace M] [ChartedSpace H M] [T2Space M]

variable
    (c : ι → PartialDiffeomorph I 𝓘(ℝ, Q) M Q ∞)
    (hcover : ∀ y : M, ∃ i, y ∈ (c i).source)
    (theta : Q → Q →L[ℝ] E) (htheta : ContDiff ℝ ∞ theta)
    (omega : ∀ y : M, TangentSpace I y ≃L[ℝ] E)
    (hinverse : ∀ i, ∀ y ∈ (c i).target, (theta y).IsInvertible)
    (hc : ∀ i, ∀ y ∈ (c i).source,
      (theta (c i y)).comp (mfderiv I 𝓘(ℝ, Q) (c i) y) =
        (omega y).toContinuousLinearMap)
    (G : Subgroup (M ≃ₜ M)) (hG : G ≤ Homeomorph.coframeAffineSubgroup omega)
    (Φ : R → G) (p₀ : M)
    (hΦ : ∀ p, ContMDiff 𝓘(ℝ, R) I ∞ (fun t => (Φ t : M ≃ₜ M) p))
    (hΦpull : ∀ p t,
      (omega ((Φ t : M ≃ₜ M) p)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun s => (Φ s : M ≃ₜ M) p) t) =
      (omega ((Φ t : M ≃ₜ M) p₀)).toContinuousLinearMap.comp
        (mfderiv 𝓘(ℝ, R) I (fun s => (Φ s : M ≃ₜ M) p₀) t))
    (e : PartialDiffeomorph 𝓘(ℝ, R) I R M ∞)
    (he : ∀ t ∈ e.source, (Φ t : M ≃ₜ M) p₀ = e t)
  (hzero : Φ 0 = 1) (hsource : 0 ∈ e.source)

/-- The topology and atlas of actual evaluation charts on the given group
of coframe-affine transformations. The open-transition proof is the actual
coframe uniqueness argument; the ambient homeomorphism topology is unused. -/
def coframeTransformationChartedSpaceCore : ChartedSpaceCore R G where
  atlas := range (Homeomorph.evaluationChart G Φ p₀ e.toPartialEquiv he)
  chartAt := Homeomorph.evaluationChart G Φ p₀ e.toPartialEquiv he
  mem_chart_source := Homeomorph.mem_evaluationChart_source G Φ p₀ e.toPartialEquiv he hzero hsource
  chart_mem_atlas := fun g => ⟨g, rfl⟩
  open_source := by
    rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    exact (evaluationChart_transition_open_smooth c hcover theta htheta omega hinverse hc
      G hG Φ p₀ hΦ hΦpull e he g h).1
  continuousOn_toFun := by
    rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
    exact (evaluationChart_transition_open_smooth c hcover theta htheta omega hinverse hc
      G hG Φ p₀ hΦ hΦpull e he g h).2.continuousOn

/-- The constructed topology and evaluation atlas genuinely make the
transformation group a smooth manifold. Smoothness of multiplication and
inversion remains a separate theorem. -/
theorem isManifold_coframeTransformationChartedSpaceCore :
    let C := coframeTransformationChartedSpaceCore c hcover theta htheta omega hinverse hc
      G hG Φ p₀ hΦ hΦpull e he hzero hsource
    letI : TopologicalSpace G := C.toTopologicalSpace
    letI : ChartedSpace R G := C.toChartedSpace
    IsManifold 𝓘(ℝ, R) ∞ G := by
  apply ChartedSpaceCore.isManifold_of_contDiffOn
  rintro _ _ ⟨g, rfl⟩ ⟨h, rfl⟩
  exact (evaluationChart_transition_open_smooth c hcover theta htheta omega hinverse hc
    G hG Φ p₀ hΦ hΦpull e he g h).2

end LocalCoframe
