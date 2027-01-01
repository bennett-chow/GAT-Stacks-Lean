/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Metric.RadialOriginCurvature
import DifferentialGeometry.Geometry.Curvature.RadialPositive
import DifferentialGeometry.Geometry.Curvature.Riemann.SectionalCurvature

/-! # Strict positive curvature of the actual filled radial metric

The punctured actual tensor theorem and the filled-origin tensor formula cover
every positive Gram plane. The application adapts the independently checked
revision0.69 API reconnaissance; no soliton equation is assumed here.
-/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Riemannian
open Set Filter
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- Strict concavity, absolute slope below one and negative tip derivative
give positive actual sectional curvature on every nondegenerate metric plane. -/
theorem radialOriginMetric_sectional_pos (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (hk : deriv A 0 < 0)
    (hs : ∀ r : ℝ, 0 < r → 0 < radialProfileWarping A r ∧
      deriv (deriv (radialProfileWarping A)) r < 0 ∧
      |deriv (radialProfileWarping A) r| < 1)
    (x u v : E)
    (hplane : 0 < (radialOriginMetric A hA h0 hne).inner x u u *
      (radialOriginMetric A hA h0 hne).inner x v v -
      ((radialOriginMetric A hA h0 hne).inner x u v) ^ 2) :
    0 < sectionalCurvature (radialOriginMetric A hA h0 hne) x u v := by
  apply (div_pos ?_ hplane).trans_eq
    (sectionalCurvature_eq_metricRm04StandardAt_div (I := 𝓘(ℝ, E))
      (radialOriginMetric A hA h0 hne) x u v).symm
  by_cases hx : x = 0
  · subst x
    rw [radialOriginMetric_rm_zero]
    have hp : 0 < ⟪u, u⟫_ℝ * ⟪v, v⟫_ℝ - ⟪u, v⟫_ℝ ^ 2 := by
      simpa only [radialOriginMetric_inner_zero] using hplane
    have hn : 0 < -6 * deriv A 0 := by linarith
    simpa only [real_inner_comm v u, pow_two] using mul_pos hn hp
  · let g := radialOriginMetric A hA h0 hne (E := E)
    have hg : (fun y : E => tangentBilinearFormToModel y (g.inner y)) =ᶠ[𝓝 x]
        radialBilinearField (radialProfileWarping A) := by
      filter_upwards [eventually_ne_nhds hx] with y hy
      ext a b
      change g.inner y a b = _
      rw [radialOriginMetric_inner, radialOriginBilinearField_eq_radialBilinearField h0 hy]
      rfl
    have hw : ContDiff ℝ ∞ (radialProfileWarping A) :=
      contDiff_id.mul (hA.comp (contDiff_id.pow 2))
    obtain ⟨hp, hc, hsl⟩ := hs ‖x‖ (norm_pos_iff.mpr hx)
    exact metricRm04StdAt_radialBilinearField_pos g hg hw hx hp hc hsl u v hplane

end DifferentialGeometry.Geometry.Riemannian
