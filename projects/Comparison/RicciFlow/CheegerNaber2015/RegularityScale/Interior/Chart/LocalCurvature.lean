/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.AmbientEntries
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.Chart.IntegratedPowers
import RicciFlow.CheegerNaber2015.RegularityScale.Interior.BallHessian

/-! # Measured local curvature bounds on geodesic balls inside a harmonic chart -/

noncomputable section
open Bundle Manifold Set Filter Metric MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.HarmonicRadius
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection Geometry.Curvature
  Geometry.Riemannian Geometry.Riemannian.VolumeComparison Tensor0SBundle Integral.Measure

def chartCurvatureMomentConstant (n : ℕ) (m L N : ℝ) :=
  finiteEnergyMomentBound (n * n) (curvatureJetRemainder n m L) (curvatureHessianFactor n m L)
    (poissonHessianConstant n (coordinateGradientBound n m) (coordinatePoissonBound n m L N))

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Coordinates n) M]
    [IsManifold (𝓡 n) ∞ M] [T2Space M] [T2Space (TangentBundle (𝓡 n) M)] [SigmaCompactSpace M]
    [ConnectedSpace M] {g : SmoothRiemannianMetric (𝓡 n) M} {o : M} {r : ℝ}
    {φ : OpenPartialHomeomorph (Coordinates n) M} {m L N : ℝ}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The scale invariant Hessian integrals of the actual covariant metric coefficients. -/
theorem IsChart.integral_hessian_ambientEntry (hn : 2 ≤ n) (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (ball 0 r) m L) (hg : RiemannianMetricComplete g)
    (hRic : ricciBoundedBelowOn g univ (-((n : ℝ) - 1))) {R : ℝ}
    (hR : 0 < R) (hRr : R ≤ r) (hr : r ≤ 1) (hbuffer : 2 * R < m * r) (hN : 0 ≤ N)
    (hRicN : ∀ y ∈ riemannianBallOf g o (2 * R),
      Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ N) (i j : ModelIndex n) :
    R ^ 4 * (∫ y in riemannianBallOf g o R, normSq0S g y 2
        (hessTensorAt g (ambientEntry g φ i j) y) ∂riemannianVolumeMeasure (𝓡 n) M g) ≤
      poissonHessianConstant n (coordinateGradientBound n m) (coordinatePoissonBound n m L N) *
        (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o R) := by
  have hdim : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by omega⟩
  have hB := h.ball_subset_image he (by linarith : 0 < 2 * R) hbuffer
  apply ball_hessian_energy_le_of_scaled_poisson hn g hg hRic o hR (hRr.trans hr)
    (coordinateGradientBound_nonneg n m) (coordinatePoissonBound_nonneg n m L hN)
    ((h.contMDiffOn_ambientEntry i j).mono hB)
  · intro y hy
    exact (h.normGradSq_ambientEntry_bound he (hB hy) i j).trans (pow_le_pow_left₀
      (div_nonneg (coordinateGradientBound_nonneg _ _) h.radius_pos.le)
      (div_le_div_of_nonneg_left (coordinateGradientBound_nonneg _ _) hR hRr) 2)
  · intro y hy
    exact (h.laplacian_ambientEntry_bound he hr (hB hy) (hRicN y hy) i j).trans
      (div_le_div_of_nonneg_left (coordinatePoissonBound_nonneg _ _ _ hN) (sq_pos_of_pos hR)
        (pow_le_pow_left₀ hR.le hRr 2))

/-- The normalized subquadratic estimate (7.15) on the actual metric ball,
with its chart-coverage margin explicit. The constant depends only on the
dimension, chart ellipticity and the upper bound for the invariant Ricci norm. -/
theorem IsChart.integral_scaled_curvature_rpow (hn : 2 ≤ n) (h : IsChart g o r φ)
    (he : IsUniformlyEllipticOn g φ (ball 0 r) m L) (hg : RiemannianMetricComplete g)
    (hRic : ricciBoundedBelowOn g univ (-((n : ℝ) - 1))) {R q : ℝ}
    (hR : 0 < R) (hRr : R ≤ r) (hr : r ≤ 1) (hbuffer : 2 * R < m * r) (hN : 0 ≤ N)
    (hRicN : ∀ y ∈ riemannianBallOf g o (2 * R),
      Real.sqrt (normSq0S g y 2 (metricRicciAt g y)) ≤ N) (hq : 0 ≤ q) (hq2 : q ≤ 2) :
    ∫ y in riemannianBallOf g o R, (R ^ 2 * riemannCurvatureNorm g y) ^ q
        ∂riemannianVolumeMeasure (𝓡 n) M g ≤
      chartCurvatureMomentConstant n m L N *
        (riemannianVolumeMeasure (𝓡 n) M g).real (riemannianBallOf g o R) := by
  have hdim : Module.finrank ℝ (Coordinates n) = n := finrank_euclideanSpace_fin
  let : NeZero (Module.finrank ℝ (Coordinates n)) := ⟨by omega⟩
  let μ := riemannianVolumeMeasure (𝓡 n) M g
  let : IsFiniteMeasureOnCompacts μ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  let B := riemannianBallOf g o R
  let K := riemannianClosedBallOf g o R
  let U := riemannianBallOf g o (2 * R)
  have hBK : B ⊆ K := fun y hy => (show riemannianEDistOf g o y < ENNReal.ofReal R from hy).le
  have hKU : K ⊆ U := fun y hy =>
    (show riemannianEDistOf g o y ≤ ENNReal.ofReal R from hy).trans_lt
    ((ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith))
  have hK : IsCompact K := hg.closedEBall_isCompact _ _
  have hU : IsOpen U := isOpen_lt (continuous_riemannianEDist g o) continuous_const
  have hB : MeasurableSet B :=
    (isOpen_lt (continuous_riemannianEDist g o) continuous_const).measurableSet
  have hUφ := h.ball_subset_image he (by linarith : 0 < 2 * R) hbuffer
  let ν := μ.restrict B
  let : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr ((measure_mono hBK).trans_lt
    hK.measure_lt_top).ne
  let F (y : M) := R ^ 2 * riemannCurvatureNorm g y
  let H (a : ModelIndex n × ModelIndex n) (y : M) :=
    normSq0S g y 2 (hessTensorAt g (ambientEntry g φ a.1 a.2) y)
  let W (a : ModelIndex n × ModelIndex n) (y : M) := R ^ 4 * H a y
  let A := curvatureJetRemainder n m L
  let C := curvatureHessianFactor n m L
  let P := poissonHessianConstant n (coordinateGradientBound n m) (coordinatePoissonBound n m L N)
  have hA : 0 ≤ A := by
    have := coordinateInverseBound_nonneg n m
    have := coordinateJetBound_nonneg n
    have := coordinateConnectionBound_nonneg n m
    dsimp only [A, curvatureJetRemainder, coordinateMetricBound]
    positivity
  have hH (a y) : 0 ≤ H a y := normSq0S_nonneg _ _ _ _
  have hi (a) : Integrable (W a) ν := by
    exact (integrableOn_normSq_hessTensorAt_of_contMDiffOn g hU hK hKU hBK
      ((h.contMDiffOn_ambientEntry a.1 a.2).mono hUφ) (μ := μ)).const_mul _
  have hV : ν.real univ = μ.real B := by simp [ν, Measure.real]
  have hE (a) : ∫ y, W a y ∂ν ≤ P * ν.real univ := by
    rw [hV, show (∫ y, W a y ∂ν) = R ^ 4 * ∫ y, H a y ∂ν from integral_const_mul ..]
    exact h.integral_hessian_ambientEntry hn he hg hRic hR hRr hr hbuffer hN hRicN a.1 a.2
  have hb : ∀ᵐ y ∂ν, F y ≤ A + C * ∑ a, Real.sqrt (W a y) := by
    filter_upwards [ae_restrict_mem hB] with y hy
    have hh := h.curvature_le_ambientHessians he (hUφ (hKU (hBK hy)))
    have hscale : R ^ 2 * (A / r ^ 2) ≤ A := by
      rw [mul_div_assoc', div_le_iff₀ (sq_pos_of_pos h.radius_pos)]
      exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR.le hRr 2) hA).trans_eq (mul_comm _ _)
    have hroot (a) : Real.sqrt (W a y) = R ^ 2 * Real.sqrt (H a y) := by
      change Real.sqrt (R ^ 4 * H a y) = _
      rw [Real.sqrt_mul (by positivity), show R ^ 4 = (R ^ 2) ^ 2 by ring,
        Real.sqrt_sq (sq_nonneg R)]
    apply (mul_le_mul_of_nonneg_left hh (sq_nonneg R)).trans
    rw [mul_add]
    apply add_le_add hscale (le_of_eq ?_)
    simp only [hroot, Fintype.sum_prod_type, ← Finset.mul_sum]
    ring
  have hFc : Continuous (fun y => F y ^ q) :=
    (continuous_const.mul (continuous_riemannCurvatureNorm g)).rpow_const (fun _ => Or.inr hq)
  have hI : Integrable (fun y => F y ^ q) ν :=
    (hFc.continuousOn.integrableOn_compact hK).mono_set hBK
  have hm := integral_rpow_le_of_finite_sqrt_energy hq hq2
    (Filter.Eventually.of_forall fun y =>
      mul_nonneg (sq_nonneg R) (riemannCurvatureNorm_nonneg g y))
    (fun a => Filter.Eventually.of_forall fun y => mul_nonneg (by positivity : 0 ≤ R ^ 4) (hH a y))
    hb hI hi hE
  rw [hV] at hm
  simpa only [Fintype.card_prod, Fintype.card_fin, finrank_euclideanSpace_fin,
    chartCurvatureMomentConstant, ν, μ, A, C, P, B] using hm

end DifferentialGeometry.HarmonicRadius
