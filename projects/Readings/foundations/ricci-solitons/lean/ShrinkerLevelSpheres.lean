/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import DifferentialGeometry.Geometry.Curvature.ConformalGaussBonnet
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.ShrinkerModelMasses

/-!
# The area and intrinsic curvature of a level sphere

A radius fraction in the round model determines both the intrinsic area and
the scalar curvature of its section. For two conformally parametrized disks
of any intrinsic metric, Gauss–Bonnet gives the same total scalar curvature
when their signed boundary terms cancel.
-/

noncomputable section

open Set MeasureTheory
open DifferentialGeometry DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.ShrinkerLevels

local notation "S2" => Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1

private local instance levelSphereMeasurable : MeasurableSpace S2 := borel S2
private local instance levelSphereBorel : BorelSpace S2 := ⟨rfl⟩

/-- For a fraction x of the limiting spherical radius, the induced round
metric has area 8πx² and pointwise intrinsic scalar curvature x⁻². -/
theorem roundSection_area_and_scalar (x : ℝ) (hx : 0 < x) (p : S2) :
    let g := scaleMetric (x ^ 2) (sq_pos_of_pos hx) roundTwoSphereShrinkerMetric
    (riemannianVolumeMeasure (I := 𝓡 2) (M := S2) g univ).toReal =
        8 * Real.pi * x ^ 2 ∧
      metricScalarAt (I := 𝓡 2) g p = (x ^ 2)⁻¹ := by
  dsimp only
  constructor
  · rw [volume_scaleMetric, finrank_euclideanSpace_fin, Measure.smul_apply, smul_eq_mul,
      riemannianVolumeMeasure_roundTwoSphereShrinkerMetric_univ_eq, Real.sqrt_sq hx.le,
      ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hx.le,
      ENNReal.toReal_ofReal (by positivity : 0 ≤ 8 * Real.pi)]
    ring
  · rw [DifferentialGeometry.Geometry.Curvature.metricScalarAt_scaleMetric,
      roundTwoSphereShrinkerMetric_scalarCurvature, mul_one]

/-- A real-valued integral of Gaussian curvature over the closed unit
disk equipped with the metric exp(2f) times its Euclidean metric. -/
def diskIntegralCurvature (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) : ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) 1,
    planeGaussianCurvature (conformalEuclideanMetric f hf) z *
      tangentTwoJacobian (conformalEuclideanMetric f hf) (x := z) (1 : ℂ) Complex.I

/-- The signed geodesic-curvature integral on the boundary of this disk. -/
def diskRimCurvature (f : ℂ → ℝ) (hf : ContDiff ℝ ∞ f) : ℝ :=
  ∫ θ in -Real.pi..Real.pi,
    let z := Complex.polarCoord.symm (1, θ)
    conformalCircleGeodesicCurvature f hf z *
      Real.sqrt ((conformalEuclideanMetric f hf).inner z (Complex.I * z) (Complex.I * z))

/-- The two disk Gauss–Bonnet formulas recombine to give total intrinsic
scalar curvature 8π once their boundary integrals cancel. -/
theorem totalScalar_of_two_disks (f g : ℂ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hrim : diskRimCurvature f hf + diskRimCurvature g hg = 0) :
    2 * (diskIntegralCurvature f hf + diskIntegralCurvature g hg) = 8 * Real.pi := by
  have first : diskIntegralCurvature f hf + diskRimCurvature f hf = 2 * Real.pi :=
    gaussBonnet_conformalDisk hf
  have second : diskIntegralCurvature g hg + diskRimCurvature g hg = 2 * Real.pi :=
    gaussBonnet_conformalDisk hg
  linarith

/-- The ordinary area in one conformal disk chart. -/
def diskArea (f : ℂ → ℝ) : ℝ :=
  ∫ z in Metric.closedBall (0 : ℂ) 1, Real.exp (2 * f z)

private theorem disk_scalar_integral_le {f : ℂ → ℝ} (hf : ContDiff ℝ ∞ f)
    (q : ℝ) (hK : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      2 * planeGaussianCurvature (conformalEuclideanMetric f hf) z ≤ q) :
    2 * diskIntegralCurvature f hf ≤ q * diskArea f := by
  let D := Metric.closedBall (0 : ℂ) 1
  have hD : IsCompact D := isCompact_closedBall _ _
  have harea : Continuous (fun z => Real.exp (2 * f z)) :=
    Real.continuous_exp.comp (continuous_const.mul hf.continuous)
  have hLap : Continuous (Laplacian.laplacian f) :=
    continuous_iff_continuousAt.mpr fun _ =>
      (hf.of_le (ENat.natCast_le_of_coe_top_le_withTop le_rfl 2)).contDiffAt.continuousAt_laplacian
  unfold diskIntegralCurvature diskArea
  rw [← integral_const_mul, ← integral_const_mul]
  refine setIntegral_mono_on ?_ ?_ Metric.isClosed_closedBall.measurableSet ?_
  · simp_rw [planeGaussianCurvature_mul_areaDensity hf]
    exact (continuous_const.mul hLap.neg).continuousOn.integrableOn_compact hD
  · exact (continuous_const.mul harea).continuousOn.integrableOn_compact hD
  · intro z hz
    rw [tangentTwoJacobian_conformalPlane hf, ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (hK z hz) (Real.exp_nonneg _)

/-- If both disks have scalar curvature bounded by a common number below
one, their total area is strictly larger than 8π. -/
theorem area_gt_eight_pi_of_scalar_upper (f g : ℂ → ℝ)
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g)
    (hrim : diskRimCurvature f hf + diskRimCurvature g hg = 0)
    {q : ℝ} (hq : q < 1)
    (hfK : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      2 * planeGaussianCurvature (conformalEuclideanMetric f hf) z ≤ q)
    (hgK : ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      2 * planeGaussianCurvature (conformalEuclideanMetric g hg) z ≤ q) :
    8 * Real.pi < diskArea f + diskArea g := by
  have htotal := totalScalar_of_two_disks f g hf hg hrim
  have hbound : 8 * Real.pi ≤ q * (diskArea f + diskArea g) := by
    rw [← htotal, mul_add, mul_add]
    exact add_le_add (disk_scalar_integral_le hf q hfK) (disk_scalar_integral_le hg q hgK)
  have hnonneg (u : ℂ → ℝ) : 0 ≤ diskArea u := integral_nonneg fun _ => Real.exp_nonneg _
  have hpos : 0 < diskArea f + diskArea g := by
    by_contra! hzero
    have heq := le_antisymm hzero (add_nonneg (hnonneg _) (hnonneg _))
    rw [heq, mul_zero] at hbound
    linarith [Real.pi_pos]
  exact hbound.trans_lt (by simpa using mul_lt_mul_of_pos_right hq hpos)

end RicciFlow.ShrinkerLevels
