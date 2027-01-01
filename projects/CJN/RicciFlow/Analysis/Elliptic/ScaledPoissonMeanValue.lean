/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.Analysis.Elliptic.ConstantPoissonMeanValue
import DifferentialGeometry.Geometry.Curvature.Metric.Scaling
import DifferentialGeometry.Geometry.Operator.NormGradSqScaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! Scale invariance of the actual constant-Poisson gradient mean-value estimate. -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace RicciFlow.Analysis.Elliptic
open DifferentialGeometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Integral.Measure Analysis

/-- The geometric Moser coefficient for the fixed pair of interior radii. -/
def constantPoissonMoserBound (n : ℕ) : ℝ :=
  (ricciMoserMeanValueBound n (1 / 4) (1 / 2) ((n - 1 : ℕ) : ℝ)
    (2 * (localRicciSobolevBound n (1 / 60)) ^ 2)) ^ 2

/-- The Moser coefficient is positive in every dimension. -/
theorem constantPoissonMoserBound_pos (n : ℕ) : 0 < constantPoissonMoserBound n := by
  unfold constantPoissonMoserBound ricciMoserMeanValueBound
  positivity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M] [T2Space (TangentBundle I M)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Metric scaling transfers the geometric pointwise estimate to every radius.
The numerator is a closed-ball energy and the denominator an open-ball volume;
no zero-measure sphere assumption is made. -/
theorem normGradSq_center_le_of_scaledRicci_constant_laplacian
    (g : SmoothRiemannianMetric I M) (hg : RiemannianMetricComplete g)
    (hn : 2 ≤ Module.finrank ℝ E) (o : M) {R : ℝ} (hR : 0 < R)
    (hRic : ricciBoundedBelowOn g (riemannianBallOf g o (2 * R))
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ) / R ^ 2))
    {u : M → ℝ} (hu : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g o (2 * R)))
    (c : ℝ) (hΔ : ∀ x ∈ riemannianBallOf g o (2 * R),
      laplacian (LeviCivita g) g u x = c) :
    normGradSqFun g u o ≤ constantPoissonMoserBound (Module.finrank ℝ E) *
      ((∫ x in riemannianClosedBallOf g o (R / 2), normGradSqFun g u x
        ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (R / 2))) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let a := (R⁻¹) ^ 2
  have ha : 0 < a := sq_pos_of_pos (inv_pos.mpr hR)
  let g' := scaleMetric a ha g
  have hball (t : ℝ) : riemannianBallOf g' o t = riemannianBallOf g o (t * R) := by
    have hh := riemannianBallOf_scaleMetric a ha g o (t * R)
    have heq : Real.sqrt a * (t * R) = t := by
      rw [show Real.sqrt a = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
      field_simp
    rwa [heq] at hh
  have hclosed (t : ℝ) :
      riemannianClosedBallOf g' o t = riemannianClosedBallOf g o (t * R) := by
    have hh := riemannianClosedBallOf_scaleMetric a ha g o (t * R)
    have heq : Real.sqrt a * (t * R) = t := by
      rw [show Real.sqrt a = R⁻¹ from Real.sqrt_sq (inv_nonneg.mpr hR.le)]
      field_simp
    rwa [heq] at hh
  have hU : IsOpen (riemannianBallOf g o (2 * R)) :=
    isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hRic' : ricciBoundedBelowOn g' (riemannianBallOf g' o 2)
      (-((Module.finrank ℝ E - 1 : ℕ) : ℝ)) := by
    intro x hx v
    have hx' : x ∈ riemannianBallOf g o (2 * R) := by rwa [hball] at hx
    change -((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (scaleMetric a ha g).inner x v v ≤
      ricciTensor (scaleMetric a ha g) x v v
    rw [scaleMetric_inner, ricciTensor_scaleMetric]
    convert hRic x hx' v using 1
    dsimp only [a]
    ring
  have hu' : ContMDiffOn I 𝓘(ℝ, ℝ) ∞ u (riemannianBallOf g' o 2) := by
    rwa [hball]
  have hΔ' : ∀ x ∈ riemannianBallOf g' o 2,
      laplacian (LeviCivita g') g' u x = a⁻¹ * c := by
    intro x hx
    have hx' : x ∈ riemannianBallOf g o (2 * R) := by rwa [hball] at hx
    change laplacian (LeviCivita (scaleMetric a ha g)) (scaleMetric a ha g) u x = _
    have hconn : LeviCivita (scaleMetric a ha g) = LeviCivita g := lcConn_scaleMetric a ha g
    rw [hconn, laplacian_scaleMetric a ha (LeviCivita g) g
      ((gradientFun_contMDiffAt g (hu.contMDiffAt
        (hU.mem_nhds hx'))).mdifferentiableAt (by simp)), hΔ x hx']
  have ho : o ∈ riemannianBallOf g' o (1 / 4) := by
    change riemannianEDistOf g' o o < ENNReal.ofReal (1 / 4 : ℝ)
    rw [riemannianEDistOf_self]
    norm_num
  have hb := normGradSq_le_meanValue_of_constant_laplacian g' (hg.scaleMetric a ha) hn o
    (a := 1 / 4) (b := 1 / 2) (by norm_num) (by norm_num) le_rfl hRic' hu' (a⁻¹ * c) hΔ' ho
  change normGradSqFun g' u o ≤ constantPoissonMoserBound (Module.finrank ℝ E) *
    ((∫ x in riemannianClosedBallOf g' o (1 / 2), normGradSqFun g' u x
      ∂riemannianVolumeMeasure I M g') /
      (riemannianVolumeMeasure I M g').real (riemannianBallOf g' o (1 / 2))) at hb
  let m : ℝ≥0∞ := ENNReal.ofReal (Real.sqrt a) ^ Module.finrank ℝ E
  have hm0 : 0 < m.toReal := by
    apply ENNReal.toReal_pos
    · exact pow_ne_zero _ (ne_of_gt (ENNReal.ofReal_pos.mpr (Real.sqrt_pos.mpr ha)))
    · exact ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hvol : riemannianVolumeMeasure I M g' = m • riemannianVolumeMeasure I M g :=
    volume_scaleMetric a ha g
  have hhalf : (1 / 2 : ℝ) * R = R / 2 := by ring
  have hnorm (x : M) : normGradSqFun g' u x = a⁻¹ * normGradSqFun g u x :=
    normGradSqFun_scaleMetric a ha g u x
  rw [hball, hclosed, hhalf, hvol, Measure.restrict_smul, integral_smul_measure,
    measureReal_ennreal_smul_apply, smul_eq_mul] at hb
  simp_rw [hnorm] at hb
  rw [integral_const_mul] at hb
  have hmass := riemannianBall_volume_ne_zero_ne_top g hg o (by positivity : 0 < R / 2)
  have hmass0 := ENNReal.toReal_pos hmass.1 hmass.2
  have heq : (m.toReal * (a⁻¹ *
      ∫ x in riemannianClosedBallOf g o (R / 2), normGradSqFun g u x
        ∂riemannianVolumeMeasure I M g)) /
      (m.toReal * (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (R / 2))) =
      a⁻¹ * ((∫ x in riemannianClosedBallOf g o (R / 2), normGradSqFun g u x
        ∂riemannianVolumeMeasure I M g) /
        (riemannianVolumeMeasure I M g).real (riemannianBallOf g o (R / 2))) := by
    field_simp
  rw [heq] at hb
  apply (mul_le_mul_iff_left₀ (inv_pos.mpr ha)).mp
  convert hb using 1 <;> ring

end RicciFlow.Analysis.Elliptic
