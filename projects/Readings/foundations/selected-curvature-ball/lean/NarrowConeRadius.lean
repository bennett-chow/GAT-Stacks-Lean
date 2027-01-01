import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHornModelObstruction

/-!
# The narrow round cone realizes the scalar-radius gradient bound

On the smooth cylinder S² × ℝ, write u for the axial variable and rescale its
scalar-one round metric by exp(-u). The radial coordinate ρ = 2 exp(-u/2)
identifies this with the regular cone dρ² + (ρ²/2)g_unit. We evaluate the
scalar, its metric gradient, and its cutoff radius on this concrete metric.
-/

set_option autoImplicit false
noncomputable section

open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Metric DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.PDE.RicciFlow.Perelman.CanonicalNeighborhood.FiniteHorn
open scoped Manifold ContDiff Topology

namespace RicciFlow.Book.ConeRadiusExample

/-- The conformal factor is exp(-u) on the scalar-one round cylinder. -/
abbrev coneMetric := conformalCylinderMetric (1 / 2)

/-- Radial distance to the missing cone vertex in the variable u. -/
def radius (x : Cylinder) : ℝ := 2 * Real.exp (-x.2 / 2)

/-- In axial coordinates the scalar is exp(u)/2; in radial coordinates it is
2/ρ². The actual Riemannian curvature appears on the left of both identities. -/
theorem scalar_and_radius (x : Cylinder) :
    metricScalarAt coneMetric x = Real.exp x.2 / 2 ∧
      metricScalarAt coneMetric x = 2 / (radius x)^2 := by
  have hscalar := metricScalarAt_conformalCylinderMetric (1/2) x
  norm_num at hscalar
  refine ⟨by linarith only [hscalar],?_⟩
  have hpow : (Real.exp (-x.2/2))^2 = Real.exp (-x.2) := by
    rw [sq,←Real.exp_add]
    congr 1
    ring
  rw [hscalar,radius,mul_pow,hpow,Real.exp_neg]
  field_simp

private theorem cone_axial_gradient (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : Cylinder) :
    coneMetric.inner x (gradFun coneMetric (fun y : Cylinder => f y.2) x)
      (gradFun coneMetric (fun y : Cylinder => f y.2) x) = Real.exp x.2 * (deriv f x.2)^2 := by
  let gS := scaleMetric 2 (by norm_num : 0 < (2 : ℝ))
    (roundMetric (E := EuclideanSpace ℝ (Fin 3)) (n := 2))
  let g := cylinderMetric gS
  let F := fun y : Cylinder => hornHeightProfile (1/2) y.2
  have hF : ContMDiff IC 𝓘(ℝ) ∞ F := (contDiff_hornHeightProfile _).contMDiff.comp contMDiff_snd
  change (conformalMetricOfContDiff g F hF).inner x _ _ = _
  change (conformalMetricOfContDiff g F hF).inner x
    (gradFun (conformalMetricOfContDiff g F hF) (fun y : Cylinder => f y.2) x)
    (gradFun (conformalMetricOfContDiff g F hF) (fun y : Cylinder => f y.2) x) = _
  rw [gradFun_conformalMetricOfContDiff,conformalMetricOfContDiff_inner]
  let v := gradFun g (fun y : Cylinder => f y.2) x
  change Real.exp (2 * F x) * g.inner x (Real.exp (-(2 * F x)) • v)
    (Real.exp (-(2 * F x)) • v) = _
  rw [(g.inner x).map_smul, smul_apply, (g.inner x v).map_smul]
  simp only [smul_eq_mul]
  have hh : g.inner x v v = (deriv f x.2)^2 := inner_gradFun_comp_height_cylinderMetric gS hf x
  rw [hh,show 2 * F x = -x.2 by dsimp [F,hornHeightProfile]; ring,neg_neg,Real.exp_neg]
  field_simp

/-- The coordinate ρ is a unit-gradient radial coordinate in the actual
conformally rescaled metric. -/
theorem radius_has_unit_gradient (x : Cylinder) :
    coneMetric.inner x (gradFun coneMetric radius x) (gradFun coneMetric radius x) = 1 := by
  let f := fun t : ℝ => 2 * Real.exp (-t / 2)
  have hf : ContDiff ℝ ∞ f := by dsimp only [f]; fun_prop
  have hfderiv : HasDerivAt f (-Real.exp (-x.2 / 2)) x.2 := by
    have hh := (((hasDerivAt_id x.2).neg.div_const 2).exp.const_mul 2)
    change HasDerivAt f (2 * (Real.exp (-x.2 / 2) * (-1 / 2))) x.2 at hh
    convert hh using 1
    ring
  have hg := cone_axial_gradient f hf x
  have heq : (fun y : Cylinder => f y.2) = radius := funext (fun _ => rfl)
  rw [heq,hfderiv.deriv,neg_sq,sq,← Real.exp_add,← Real.exp_add] at hg
  simpa only [show x.2 + (-x.2 / 2 + -x.2 / 2) = 0 by ring,Real.exp_zero] using hg

/-- The scalar gradient saturates |∇R| ≤ √2 R^(3/2) at every point. -/
theorem exact_scalar_gradient (x : Cylinder) :
    coneMetric.inner x (gradFun coneMetric (metricScalarAt coneMetric) x)
      (gradFun coneMetric (metricScalarAt coneMetric) x) = 2 * (metricScalarAt coneMetric x)^3 := by
  let f := fun t : ℝ => Real.exp t / 2
  have heq : metricScalarAt coneMetric = fun y : Cylinder => f y.2 :=
    funext (fun y => (scalar_and_radius y).1)
  have hf : ContDiff ℝ ∞ f := Real.contDiff_exp.div_const _
  have hd : deriv f x.2 = Real.exp x.2 / 2 := ((Real.hasDerivAt_exp x.2).div_const 2).deriv
  rw [heq,cone_axial_gradient f hf,hd]
  dsimp only [f]
  ring

/-- Clipping at q leaves a line of slope 1/√2 in the high-curvature region
and a constant in the low-curvature region. -/
theorem stopped_radius_on_cone {q : ℝ} (hq : 0 < q) (x : Cylinder) :
    (Real.sqrt (max q (metricScalarAt coneMetric x)))⁻¹ =
      min (Real.sqrt q)⁻¹ (radius x / Real.sqrt 2) := by
  have hρ : 0 < radius x := by dsimp only [radius]; positivity
  have hR : 0 < metricScalarAt coneMetric x := (scalar_and_radius x).1 ▸ by positivity
  have hscale : (Real.sqrt (metricScalarAt coneMetric x))⁻¹ = radius x / Real.sqrt 2 := by
    rw [(scalar_and_radius x).2,Real.sqrt_div (by norm_num),Real.sqrt_sq hρ.le,inv_div]
  rw [← hscale]
  rcases le_total q (metricScalarAt coneMetric x) with hlo | hhi
  · rw [max_eq_right hlo,min_eq_right (inv_anti₀ (Real.sqrt_pos.mpr hq) (Real.sqrt_le_sqrt hlo))]
  · rw [max_eq_left hhi,min_eq_left (inv_anti₀ (Real.sqrt_pos.mpr hR) (Real.sqrt_le_sqrt hhi))]

end RicciFlow.Book.ConeRadiusExample
