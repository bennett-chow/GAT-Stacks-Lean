/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.SpatialSmoothInput
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Source.OneEnd
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Chart.MarkedHeights

/-!
# The smooth spherical end from spatial limits and one transverse spherical collar

The local scalar-normalized cylinder limits control curvature at every escaping
sequence. A cofinal family of embedded full spherical collars supplies one
transverse level above the normal-flow threshold. The steady segment index
estimate rules out multiple ends, so that this spherical section is the entire
level. Hamilton normalization uses the same collars at shifted heights.
-/

noncomputable section
open Set Filter Manifold
open scoped Topology Manifold ContDiff
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Metric
open DifferentialGeometry.Geometry.Riemannian BryantLaw
namespace BryantBlueprint
local notation "I₄" => 𝓘(ℝ, Cart)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace Cart M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- The full smooth spherical-end conclusion from local scalar-radius limits and
cofinal whole-link transverse necks on the original, unnormalized soliton. -/
def SmoothSphericalEndInput.ofTransverseNecksAndScalarCylinderCharts
    (hcyl : SmoothCylindricalModel g f → HasSubsequentialScalarCylinderCharts g (cocompact M) id)
    (hnecks : SmoothCylindricalModel g f → HasCofinalTransverseSphericalNecks f) :
    SmoothSphericalEndInput g f := by
  apply SmoothSphericalEndInput.ofScalarCylinderCharts hcyl
  intro H p a ha _ he
  let := H.connected
  let G := scaleMetric a ha g
  let F := f - ContMDiffMap.const (f p)
  have hf := (H.raw_of_scalar_cylinder_charts (hcyl H)).2
  have hR := H.scalar_tendsto_zero_of_scalar_cylinder_charts (hcyl H)
  have hone := SphericalEnd.exists_preconnected_cocompact_of_steady_exhaustion
    g f H.complete H.steady hf
  have hscalar : Tendsto (metricScalarAt G) (cocompact M) (𝓝 0) := by
    have h := (tendsto_const_nhds (x := a⁻¹)).mul hR
    rw [mul_zero] at h
    exact h.congr (fun x => (metricScalarAt_scaleMetric a ha g x).symm)
  have hham (x : M) : metricScalarAt G x + normGradSqFun G F x = 1 := by
    change hamiltonEnergy G F x = 1
    rw [hamiltonEnergy_scale_shift,he,inv_mul_cancel₀ ha.ne']
  have hchart := NormalEndChart.eventually_exists_of_transverse_neck
    (H.complete.scaleMetric a ha) hham (tendsto_atTop_add_const_right _ (-f p) hf) hscalar hone
  obtain ⟨B,hB⟩ := eventually_atTop.mp hchart
  obtain ⟨c,hc,Φ,l,r,hlr,hs,hd,he'⟩ := (hnecks H).sub_const (f p) B
  obtain ⟨C,_,_⟩ := hB c hc Φ hlr hs hd he'
  exact ⟨C⟩

end BryantBlueprint
