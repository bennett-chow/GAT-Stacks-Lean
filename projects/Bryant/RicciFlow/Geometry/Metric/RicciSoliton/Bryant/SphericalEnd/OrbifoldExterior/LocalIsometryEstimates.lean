/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialScalarDecay

/-! # Cylindrical curvature estimates transfer to an isometric open exterior

All tensor estimates are intrinsic local contractions. A normal-flow chart on
an open exterior can consequently use the scalar-cylinder charts of the whole
regular manifold without extending the markings across its omitted boundary.
-/
noncomputable section
open Set Filter Manifold Bundle
open scoped Topology ContDiff Manifold
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.CheegerGromovCompactness
open BryantLaw
namespace BryantBlueprint.NormalEndChart
local notation "I₄" => 𝓘(ℝ, Cart)
local notation "L∞" => comap (norm : Cart → ℝ) atTop
variable {M N : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [TopologicalSpace N] [ChartedSpace Cart N] [IsManifold I₄ ∞ N] [T3Space N]
  {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Transfer the scale-invariant Laplacian and Ricci ratios and the entire
ambient curvature-jet bound to the physical normal chart across a local isometry. -/
theorem ambient_estimates_of_local_isometry_cylinder_charts (C : NormalEndChart g f)
    (hs : PositiveSolitonChart g f) (G : SmoothRiemannianMetric I₄ N)
    (F : M → N) (hF : IsLocalDiffeomorph I₄ I₄ ∞ F) (hpull : localPullMetric G F hF = g)
    (hR : Tendsto (fun z => metricScalarAt g (C.chart z)) L∞ (𝓝 0))
    (D : HasSubsequentialScalarCylinderCharts G L∞ (F ∘ C.chart)) :
    C.ScaledCurvatureEstimates ∧
    Tendsto (fun z => ΔG g ⟨metricScalarAt g,metricScalar_smooth g⟩ (C.chart z) /
      metricScalarAt g (C.chart z) ^ 2) L∞ (𝓝 0) ∧
    Tendsto (fun z => normSq0S g (C.chart z) 2 (metricRicciAt g (C.chart z)) /
      metricScalarAt g (C.chart z) ^ 2) L∞ (𝓝 (1 / 3 : ℝ)) := by
  have hscalar (x : M) : metricScalarAt g x = metricScalarAt G (F x) := by
    rw [← hpull,metricScalarAt_localPull]
  have hpos : ∀ᶠ z in L∞, 0 < metricScalarAt g (C.chart z) := by
    filter_upwards [D.eventually_scalar_pos] with z hz
    rwa [hscalar]
  have hL (x : M) := laplacian_scalar_eq_of_local_isometry g G F hF
    (fun z a b => hpull ▸ localPullMetric_inner G F hF z a b) x
  simp only [laplacian_levi_eq _ (metricScalar_smooth _)] at hL
  have hRic (x : M) := Geometry.Tensor.normSq0S_localPullMetric_cross G F hF x _ _
    (fun v => Geometry.Tensor.metricRicciAt_localPullMetric G F hF x v)
  simp only [hpull] at hRic
  obtain ⟨hΔ,hRic'⟩ := D.curvature_ratios
  simp only [Function.comp_apply] at hΔ hRic'
  simp_rw [← hscalar,← hL] at hΔ
  simp_rw [← hscalar,← hRic] at hRic'
  refine ⟨C.scaledCurvatureEstimates_of_scalar_rescalings hpos
    (C.scalar_leading_of_cylindrical_curvature hs.soliton hR hpos hΔ hRic') ?_,hΔ,hRic'⟩
  intro k
  obtain ⟨B,hB,hjet⟩ := D.curvature_jet_uniform k
  refine ⟨B,hB,?_⟩
  filter_upwards [hjet] with z hz
  intro hr
  have he (x : M) : normSq0S g x (4+k) (iterCov g 4 (metricRm04 g) k x) =
      normSq0S G (F x) (4+k) (iterCov G 4 (metricRm04 G) k (F x)) := by
    rw [← hpull]
    exact Geometry.Tensor.normSq0S_iterCov_localPullMetric G F hF _ _
      (fun y v => Geometry.Tensor.metricRm04At_localPullMetric G F hF y v) k x
  have h := hz ((hscalar (C.chart z)) ▸ hr)
  dsimp only at h ⊢
  rw [curvature_normSq_rescale] at h ⊢
  rw [he,hscalar]
  exact h

end BryantBlueprint.NormalEndChart
