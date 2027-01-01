/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.PointedInitialCharts
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.PointedSmoothLimit
import RicciFlow.Geometry.Metric.RicciSoliton.Bryant.SphericalEnd.Parabolic.Normalization

/-! # Pointed smooth shrinking-cylinder convergence from the original steady source

This is the parabolic formulation in Law's Definition 1.1 for the spherical
case. The input is the original closed-flow steady singularity model and one
round-cylinder tangent. The scale and time gauge in the conclusion are the
ones belonging to the original unnormalized metric.
-/
noncomputable section
open Set Filter Manifold DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature
open scoped Topology Manifold ContDiff
namespace BryantBlueprint
open SphericalEnd
local notation "I₄" => 𝓘(ℝ, Euc 4)
variable {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc 4) M] [IsManifold I₄ ∞ M]
  [T3Space M] [SigmaCompactSpace M] {g : SmoothRiemannianMetric I₄ M} {f : C^∞⟮I₄, M; ℝ⟯}

/-- Every escaping sequence, at every positive sequence of scales calibrated
by the scalar curvature, converges smoothly on `[0,1)` to `4(1−t)γ + dz²` in
pointed time-independent charts. -/
theorem SmoothCylindricalModel.pointed_smooth_cylinder_limit (H : SmoothCylindricalModel g f)
    (p : ℕ → M) (hp : Tendsto p atTop (cocompact M)) (r : ℕ → ℝ) (hr : ∀ n, 0 < r n)
    (hsc : Tendsto (fun n => r n * metricScalarAt g (p n)) atTop (𝓝 (3 / 2 : ℝ)))
    (α : RoundLink) : letI : ConnectedSpace M := H.connected
    HasPointedSmoothCylinderLimit (fun n => pointedCanonicalMetric H.complete H.steady (r n) (hr n))
      p α := by
  let : ConnectedSpace M := H.connected
  obtain ⟨o,c,hc,_,_,hN,C,_,hE,_⟩ := H.sphericalEnd
  let r' n := c * r n
  have hr' (n : ℕ) : 0 < r' n := mul_pos hc (hr n)
  have hsc' : Tendsto (fun n => r' n * metricScalarAt (scaleMetric c hc g) (p n))
      atTop (𝓝 (3 / 2 : ℝ)) :=
    hsc.congr fun n => (normalized_scale_mul_scalar g hc (r n) (p n)).symm
  obtain ⟨D⟩ := H.pointedCylinderWindows_scaleMetric c hc p r' hp hr' hsc' α
  have hF := tendsto_atTop_add_const_right _ (-f o)
    (((smoothSphericalEndInput g f).raw H).2.comp hp)
  have h := D.pointed_smooth_canonical_limit C hN.toChart hN.2.2.1 hE
    (by change Tendsto (fun n => f (p n) - f o) atTop atTop
        simpa only [sub_eq_add_neg,Function.comp_apply] using hF) hsc'
  have he (n : ℕ) : pointedCanonicalMetric hN.2.2.1 hN.toChart.soliton (r' n) (D.scale_pos n) =
      pointedCanonicalMetric H.complete H.steady (r n) (hr n) := by
    funext t
    exact normalized_pointed_parabolic_metric g f H.complete H.steady hc (f o) (hr n) t
  simpa only [he] using h

end BryantBlueprint
