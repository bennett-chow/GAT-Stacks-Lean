/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Geometry.Curvature.ConformalGaussBonnet
import DifferentialGeometry.Geometry.Curvature.DimensionTwo.SectionalCurvature
import DifferentialGeometry.Analysis.Integration.Measure.Conformal
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Euclidean

/-! # Scalar curvature mass on a conformal disk

Gauss–Bonnet bounds the actual nonnegative scalar curvature measure of the
closed Euclidean unit disk by `4π` when the integrated signed boundary
geodesic curvature is nonnegative. The metric is smooth on the whole plane;
no completeness or global total curvature bound is assumed.
-/
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.VolumeDichotomy

private theorem planeGaussian_eq_half_scalar
    (g : SmoothRiemannianMetric 𝓘(ℝ, ℂ) ℂ) (z : ℂ) :
    planeGaussianCurvature g z = metricScalarAt g z / 2 := by
  have hLI : LinearIndependent ℝ ![(1 : ℂ), Complex.I] := by
    simpa only [Complex.coe_basisOneI] using Complex.basisOneI.linearIndependent
  have hsec : sectionalCurvature (I := 𝓘(ℝ, ℂ)) g z (1 : ℂ) Complex.I =
      planeGaussianCurvature g z := by
    erw [sectionalCurvature_eq_metricRm04StandardAt_div]
    rfl
  rw [← hsec]
  exact sectionalCurvature_eq_scalar_div_two_of_finrank_eq_two
    g Complex.finrank_real_complex z (1 : ℂ) Complex.I hLI

private theorem conformalPlane_volume {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f) :
    riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ (conformalEuclideanMetric f hf) =
      (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (Real.exp (2 * f z))) := by
  let u : C^∞⟮𝓘(ℝ, ℂ), ℂ; ℝ⟯ := ⟨f, hf.contMDiff⟩
  have hmetric : conformalEuclideanMetric f hf =
      DifferentialGeometry.conformalMetric (euclideanMetric ℂ) u := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  have heuc : Geometry.euclideanMetric ℂ = (DifferentialGeometry.euclideanMetric (E := ℂ)) := by
    apply SmoothRiemannianMetric.ext_inner
    intro x v w
    rfl
  rw [hmetric, riemannianVolumeMeasure_conformalMetric, heuc,
    riemannianVolumeMeasure_euclideanMetric]
  simp only [Complex.finrank_real_complex, Nat.cast_ofNat]
  rfl

/-- The scalar-curvature measure on a smooth conformal unit disk is at most
`4π` if scalar is nonnegative there and the integrated signed geodesic
curvature of its counterclockwise boundary is nonnegative. -/
theorem conformalDisk_scalar_mass_le_four_pi
    {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (hscalar : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      0 ≤ metricScalarAt (conformalEuclideanMetric f hf) z)
    (hboundary : 0 ≤ ∫ θ in -Real.pi..Real.pi,
      let z := Complex.polarCoord.symm (1, θ)
      conformalCircleGeodesicCurvature f hf z *
        Real.sqrt ((conformalEuclideanMetric f hf).inner z
          (Complex.I * z) (Complex.I * z))) :
    ((riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ (conformalEuclideanMetric f hf)).withDensity
      (fun z => ENNReal.ofReal (metricScalarAt (conformalEuclideanMetric f hf) z)))
        (Metric.closedBall (0 : ℂ) 1) ≤ ENNReal.ofReal (4 * Real.pi) := by
  let g := conformalEuclideanMetric f hf
  let F := fun z => Real.exp (2 * f z) * metricScalarAt g z
  have hFcont : Continuous F :=
    ((Real.continuous_exp.comp (continuous_const.mul hf.continuous)).mul
      (metricScalar_smooth g).continuous)
  have hFint : IntegrableOn F (Metric.closedBall (0 : ℂ) 1) :=
    hFcont.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hFpos : 0 ≤ᵐ[volume.restrict (Metric.closedBall (0 : ℂ) 1)] F := by
    filter_upwards [ae_restrict_mem measurableSet_closedBall] with z hz
    exact mul_nonneg (Real.exp_pos _).le (hscalar z hz)
  have hmass : ((riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ g).withDensity
      (fun z => ENNReal.ofReal (metricScalarAt g z))) (Metric.closedBall (0 : ℂ) 1) =
      ENNReal.ofReal (∫ z in Metric.closedBall (0 : ℂ) 1, F z) := by
    rw [show riemannianVolumeMeasure 𝓘(ℝ, ℂ) ℂ g =
      (volume : Measure ℂ).withDensity (fun z => ENNReal.ofReal (Real.exp (2 * f z)))
      from conformalPlane_volume hf]
    have hweight : Measurable (fun z => ENNReal.ofReal (Real.exp (2 * f z))) :=
      (Real.continuous_exp.comp (continuous_const.mul hf.continuous)).measurable.ennreal_ofReal
    have hcurv : Measurable (fun z => ENNReal.ofReal (metricScalarAt g z)) :=
      (metricScalar_smooth g).continuous.measurable.ennreal_ofReal
    rw [← withDensity_mul volume hweight hcurv]
    rw [withDensity_apply _ measurableSet_closedBall,
      ofReal_integral_eq_lintegral_ofReal hFint hFpos]
    apply setLIntegral_congr_fun measurableSet_closedBall
    intro z hz
    exact (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
  rw [hmass]
  apply ENNReal.ofReal_le_ofReal
  have hgb := gaussBonnet_conformalDisk hf
  have hident : (fun z => planeGaussianCurvature g z *
      tangentTwoJacobian g (x := z) (1 : ℂ) Complex.I) = fun z => (1 / 2 : ℝ) * F z := by
    funext z
    rw [planeGaussian_eq_half_scalar, tangentTwoJacobian_conformalPlane hf]
    dsimp [F]
    ring
  change (∫ z in Metric.closedBall (0 : ℂ) 1,
      planeGaussianCurvature g z * tangentTwoJacobian g (x := z) (1 : ℂ) Complex.I) + _ = _ at hgb
  rw [hident, integral_const_mul] at hgb
  linarith

end RicciFlow.VolumeDichotomy
