/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.Scalar.Recovered.Analysis.Elliptic.OriginalUnitBallGradientTolerance

/-! Original-error sharp gradients at every positive radius with one tolerance. -/
noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff ENNReal Topology
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Operator Geometry.Connection Geometry.Curvature
  Integral.Measure Geometry.Riemannian.VolumeComparison
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
universe u

/-- One tolerance precedes the radius as well as all geometric and function data.
The Ricci error has its actual inverse-square scaling; the normalized gradient
error and the gradient conclusion are unchanged by simultaneous metric/function scaling. -/
theorem exists_pos_original_radius_gradient_tolerance
    (hn : 2 ≤ Module.finrank ℝ E) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧
    ∀ (M : Type u) [TopologicalSpace M] [ChartedSpace H M]
    [IsManifold I ∞ M] [T2Space M] [T2Space (TangentBundle I M)]
    [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric I M) (_ : RiemannianMetricComplete g)
    (o : M) (R : ℝ) (_ : 0 < R),
    letI : MeasurableSpace M := borel M
    ∀ (_ : ricciBoundedBelowOn g (riemannianBallOf g o (2 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ) / R ^ 2))
    (u : M → ℝ) (_ : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (2 * R)))
    (_ : ∀ x ∈ riemannianBallOf g o (2 * R), laplacian (LeviCivita g) g u x = 0)
    (_ : IntegrableOn (fun x => (normGradSqFun g u x - 1) ^ 2)
      (riemannianBallOf g o (2 * R)) (riemannianVolumeMeasure I M g))
    (_ : (∫ x in riemannianBallOf g o (2 * R), (normGradSqFun g u x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g) ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (2 * R))),
    ∀ x ∈ riemannianBallOf g o R,
      normGradSqFun g u x ≤ 1 + η ∧ Real.sqrt (normGradSqFun g u x) ≤ 1 + η := by
  obtain ⟨δ, hδ, hδ1, hgood⟩ :=
    exists_pos_original_unit_ball_gradient_tolerance (I := I) hn hη
  refine ⟨δ, hδ, hδ1, ?_⟩
  intro M _ _ _ _ _ _ _ g hg o R hR
  let : MeasurableSpace M := borel M
  let : BorelSpace M := ⟨rfl⟩
  intro hRic u hu hharm hGi hG
  let a := (R⁻¹) ^ 2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr hR)
  let g' := scaleMetric a ha g
  let v : M → ℝ := R⁻¹ • u
  have hball (t : ℝ) : riemannianBallOf g' o t = riemannianBallOf g o (t * R) := by
    have hh := riemannianBallOf_scaleMetric a ha g o (t * R)
    have heq : Real.sqrt a * (t * R) = t := by
      rw [show Real.sqrt a = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
      field_simp
    rwa [heq] at hh
  have hU := isOpen_lt (continuous_riemannianEDist g o)
    (continuous_const (y := ENNReal.ofReal (2 * R)))
  have hv : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ v (riemannianBallOf g' o 2) := by
    rw [hball]
    exact contMDiffOn_const.mul hu
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' o 2)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-δ)) := by
    intro x hx w
    change _ * (scaleMetric a ha g).inner x w w ≤ ricciTensor (scaleMetric a ha g) x w w
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    have hx' : x ∈ riemannianBallOf g o (2 * R) := by rwa [hball] at hx
    convert hRic x hx' w using 1
    dsimp only [a]
    ring
  have hnorm (x : M) (hx : x ∈ riemannianBallOf g o (2 * R)) :
      normGradSqFun g' v x = normGradSqFun g u x := by
    change normGradSqFun (scaleMetric a ha g) (R⁻¹ • u) x = _
    rw [normGradSqFun_scaleMetric]
    rw [normGradSqFun_def, Geometry.Operator.gradFun_const_smul g R⁻¹
      ((hu.contMDiffAt (hU.mem_nhds hx)).mdifferentiableAt (by simp))]
    simp only [map_smul, smul_apply, smul_eq_mul]
    change a⁻¹ * (R⁻¹ * (R⁻¹ * normGradSqFun g u x)) = _
    dsimp only [a]
    field_simp
  have hharm' : ∀ x ∈ riemannianBallOf g' o 2, laplacian (LeviCivita g') g' v x = 0 := by
    intro x hx
    have hx' : x ∈ riemannianBallOf g o (2 * R) := by rwa [hball] at hx
    have hlocal : ∀ᶠ y in 𝓝 x, MDifferentiableAt I 𝓘(ℝ, ℝ) u y := by
      filter_upwards [hU.mem_nhds hx'] with y hy
      exact (hu.contMDiffAt (hU.mem_nhds hy)).mdifferentiableAt (by simp)
    have hvlocal : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ v x :=
      (contMDiffOn_const.mul hu).contMDiffAt (hU.mem_nhds hx')
    have hconn : LeviCivita (scaleMetric a ha g) = LeviCivita g := lcConn_scaleMetric a ha g
    change laplacian (LeviCivita (scaleMetric a ha g)) (scaleMetric a ha g) v x = 0
    rw [hconn, laplacian_scaleMetric a ha (LeviCivita g) g
      ((gradientFun_contMDiffAt g hvlocal).mdifferentiableAt (by simp))]
    change a⁻¹ * laplacian (LeviCivita g) g (R⁻¹ • u) x = 0
    rw [laplacian_smul_at (LeviCivita g) g R⁻¹ hlocal
      ((gradientFun_contMDiffAt g (hu.contMDiffAt
        (hU.mem_nhds hx'))).mdifferentiableAt (by simp)), hharm x hx', mul_zero, mul_zero]
  let c : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt a) ^ Module.finrank ℝ E
  have hcfin : c ≠ ⊤ := ENNReal.pow_ne_top (by finiteness)
  have hvol : riemannianVolumeMeasure I M g' = c • riemannianVolumeMeasure I M g :=
    volume_scaleMetric a ha g
  have hae : (fun x => (normGradSqFun g' v x - 1) ^ 2) =ᵐ[
      (riemannianVolumeMeasure I M g).restrict (riemannianBallOf g o (2 * R))]
      (fun x => (normGradSqFun g u x - 1) ^ 2) := by
    filter_upwards [ae_restrict_mem (μ := riemannianVolumeMeasure I M g) hU.measurableSet]
      with x hx
    rw [hnorm x hx]
  have hGi' : IntegrableOn (fun x => (normGradSqFun g' v x - 1) ^ 2)
      (riemannianBallOf g' o 2) (riemannianVolumeMeasure I M g') := by
    rw [hball, hvol]
    change Integrable _ ((c • riemannianVolumeMeasure I M g).restrict _)
    rw [Measure.restrict_smul]
    exact (hGi.congr hae.symm).smul_measure hcfin
  have hG' : (∫ x in riemannianBallOf g' o 2, (normGradSqFun g' v x - 1) ^ 2
      ∂riemannianVolumeMeasure I M g') ≤
      δ ^ 2 * (riemannianVolumeMeasure I M g').real (riemannianBallOf g' o 2) := by
    rw [hball, hvol, Measure.restrict_smul, integral_smul_measure,
      measureReal_ennreal_smul_apply, smul_eq_mul, integral_congr_ae hae]
    nlinarith only [mul_le_mul_of_nonneg_left hG (ENNReal.toReal_nonneg : 0 ≤ c.toReal)]
  have hh := hgood M g' (hg.scaleMetric a ha) o hRic' v hv hharm' hGi' hG'
  intro x hx
  have hx' : x ∈ riemannianBallOf g' o 1 := by rwa [hball, one_mul]
  have hx2 := riemannianBallOf_mono g o (by linarith : R ≤ 2 * R) hx
  simpa only [hnorm x hx2] using hh x hx'
end DifferentialGeometry
