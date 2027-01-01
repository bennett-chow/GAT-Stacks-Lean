/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Calculus.RadialHessian
import RicciFlow.Geometry.Operator.EuclideanHessianConnection
import RicciFlow.Geometry.Operator.EuclideanHessian
import RicciFlow.Geometry.Metric.RadialOriginCurvatureCoefficients
import DifferentialGeometry.Geometry.Metric.RadialConnection

/-! # Actual intrinsic Hessian of a smooth radial potential -/

noncomputable section
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Operator Filter Set
open scoped Manifold ContDiff Topology InnerProductSpace

namespace DifferentialGeometry.Geometry.Riemannian

/-- Smooth radial connection correction for squared-radius scalar potentials. -/
def radialOriginConnectionCoeff (A : ℝ → ℝ) : ℝ → ℝ :=
  dslope (fun s => 1 - A s * radialProfileSlope A s) 0

theorem contDiff_radialOriginConnectionCoeff {A : ℝ → ℝ} (hA : ContDiff ℝ ∞ A) :
    ContDiff ℝ ∞ (radialOriginConnectionCoeff A) :=
  (contDiff_const.sub (hA.mul (contDiff_radialProfileSlope hA))).dslope 0

theorem mul_radialOriginConnectionCoeff {A : ℝ → ℝ} (h0 : A 0 = 1) (s : ℝ) :
    s * radialOriginConnectionCoeff A s = 1 - A s * radialProfileSlope A s := by
  have h := sub_smul_dslope (fun t => 1 - A t * radialProfileSlope A t) 0 s
  simpa only [radialOriginConnectionCoeff, sub_zero, smul_eq_mul, radialProfileSlope,
    h0, mul_zero, zero_mul, add_zero, mul_one, sub_self, sub_zero] using h

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

private theorem radialOriginMetric_connection_inner
    (A : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (x u v : E) (hx : x ≠ 0) :
    ⟪x, (LeviCivita (radialOriginMetric A hA h0 hne)) (fun _ : E => v) x u⟫_ℝ =
      radialOriginConnectionCoeff A (‖x‖ ^ 2) *
        (‖x‖ ^ 2 * ⟪u, v⟫_ℝ - ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ) := by
  let g := radialOriginMetric A hA h0 hne (E := E)
  have hg : (fun y : E => tangentBilinearFormToModel y (g.inner y)) =ᶠ[𝓝 x]
      radialBilinearField (radialProfileWarping A) := by
    filter_upwards [eventually_ne_nhds hx] with y hy
    ext a b
    change g.inner y a b = _
    rw [radialOriginMetric_inner, radialOriginBilinearField_eq_radialBilinearField h0 hy]
    rfl
  have hw : ContDiff ℝ ∞ (radialProfileWarping A) :=
    contDiff_id.mul (hA.comp (contDiff_id.pow 2))
  have hn : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have han := hne (‖x‖ ^ 2) (sq_nonneg _)
  have hwne : radialProfileWarping A ‖x‖ ≠ 0 := mul_ne_zero hn han
  have hc := leviCivita_const_of_radialBilinearField g hg
    ((hw.differentiable (by simp) ‖x‖).hasDerivAt) hx hwne u v
  dsimp only at hc
  have hp := congrArg (fun z : E => ⟪x, z⟫_ℝ) hc
  change ⟪x, (LeviCivita g) (fun _ : E => v) x u⟫_ℝ = _ at hp
  rw [hp, deriv_radialProfileWarping hA]
  simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq,
    radialProfileWarping]
  have hH := mul_radialOriginConnectionCoeff h0 (‖x‖ ^ 2)
  field_simp
  linear_combination -(‖x‖ ^ 2 * ⟪u, v⟫_ℝ - ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ) *
    A (‖x‖ ^ 2) * hH

/-- The full actual Hessian, including the origin, with smooth Cartesian coefficients. -/
theorem radialOriginMetric_hessFun
    (A B : ℝ → ℝ) (hA : ContDiff ℝ ∞ A) (hB : ContDiff ℝ ∞ B) (h0 : A 0 = 1)
    (hne : ∀ s : ℝ, 0 ≤ s → A s ≠ 0) (x u v : E) :
    hessFun (radialOriginMetric A hA h0 hne) (fun y : E => B (‖y‖ ^ 2)) x u v =
      2 * A (‖x‖ ^ 2) * radialProfileSlope A (‖x‖ ^ 2) * deriv B (‖x‖ ^ 2) * ⟪u, v⟫_ℝ +
        (4 * deriv (deriv B) (‖x‖ ^ 2) +
          2 * deriv B (‖x‖ ^ 2) * radialOriginConnectionCoeff A (‖x‖ ^ 2)) *
            ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ := by
  by_cases hx : x = 0
  · subst x
    rw [hessFun_comp_norm_sq_zero _ hB]
    simp [radialProfileSlope, h0]
  · have hf : ContDiff ℝ ∞ (fun y : E => B (‖y‖ ^ 2)) :=
      hB.comp (contDiff_norm_sq ℝ (E := E))
    rw [hessFun_eq_fderiv_fderiv_sub_connection (E := E)
        (radialOriginMetric A hA h0 hne) hf x u v,
      fderiv_fderiv_comp_norm_sq (hB.of_le (by simp)) x u v,
      fderiv_comp_norm_sq x (hB.differentiable (by simp) _)]
    change 2 * deriv B (‖x‖ ^ 2) * ⟪u, v⟫_ℝ +
      4 * deriv (deriv B) (‖x‖ ^ 2) * ⟪x, u⟫_ℝ * ⟪x, v⟫_ℝ -
      deriv B (‖x‖ ^ 2) * (2 * ⟪x,
        (LeviCivita (radialOriginMetric A hA h0 hne)) (fun _ : E => v) x u⟫_ℝ) = _
    rw [radialOriginMetric_connection_inner A hA h0 hne x u v hx]
    have hH := mul_radialOriginConnectionCoeff h0 (‖x‖ ^ 2)
    linear_combination -2 * deriv B (‖x‖ ^ 2) * ⟪u, v⟫_ℝ * hH

end DifferentialGeometry.Geometry.Riemannian
