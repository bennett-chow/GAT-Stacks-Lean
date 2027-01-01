/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
-/
import RicciFlow.VolumeDichotomy.RadialCurvatureMoment
import RicciFlow.VolumeDichotomy.CanonicalRebaseAtPole
import DifferentialGeometry.Geometry.Flow.RicciFlow.Perelman.KappaSolutions.CrossModelBallTransport
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Pullback
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling
import DifferentialGeometry.Analysis.Integration.Measure.Pullback

/-! # Curvature mass of the canonical unit ball based at a potential minimum -/

noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow.Soliton DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.RicciFlow.Perelman.KappaSolutions
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E H M : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Every minimizing point of the potential is stationary under each
canonical spatial identification. -/
theorem canonicalPoleDiffeomorph_fixes_minimum (hn : normalizedGradientRicciSoliton g f)
    (p : M) (hp : IsMinOn (f : M → ℝ) univ p) (t : ℝ) :
    canonicalPoleDiffeomorph hn t p = p := by
  have hz : gradFun g f p = 0 := gradientFun_eq_zero_of_isLocalMin g
    (Eventually.of_forall (isMinOn_univ_iff.mp hp)) (f.contMDiff.mdifferentiableAt (by simp))
  have hc : IsMIntegralCurve (fun _ : ℝ => p) (fun y => gradFun g f y) := isMIntegralCurve_const hz
  have hφ : IsMIntegralCurve (fun r => canonicalFlowMap g f 1 hn.1 hn.2.1 r p)
      (fun y => gradFun g f y) := by
    unfold canonicalFlowMap
    exact curveAt_integralCurve _ _ p
  have hreg := (gradFun_contMDiff_total_section g f.contMDiff).of_le (by simp : (1:WithTop ℕ∞) ≤ ∞)
  have hinitial := congrFun (canonicalFlowMap_zero g f 1 hn.1 hn.2.1) p
  exact (canonicalFlowDiffeomorph_apply g f 1 hn.1 hn.2.1 _ p).trans
    (congrFun (integralCurve_eq_of_agree_zero _ hreg hφ hc hinitial) _)

omit [T2Space (TangentBundle I M)] [ConnectedSpace M] in
/-- Integrated curvature power on the actual open metric ball. -/
def openBallCurvatureMoment (g : SmoothRiemannianMetric I M) (p : M) (r ε : ℝ) : ℝ :=
  ∫ x in riemannianBallOf g p r, riemannNorm g x ^ (2-ε) ∂riemannianVolumeMeasure I M g

omit [I.Boundaryless] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem riemannNorm_eq_order_zero (g : SmoothRiemannianMetric I M) (x : M) :
    riemannNorm g x = curvDerivNorm 0 g x := by
  rw [curvDerivNorm, curvDerivNormSq, curvCovDeriv_normSq_eq]
  rfl

omit [T2Space (TangentBundle I M)] [ConnectedSpace M] in
/-- Change variables under the actual diffeomorphism and pullback metric. -/
theorem openBallCurvatureMoment_pullback (g : SmoothRiemannianMetric I M) (Φ : M ≃ₘ⟮I, I⟯ M)
    (p : M) (r ε : ℝ) :
    openBallCurvatureMoment (Diffeomorph.pullbackMetric g Φ) p r ε =
      openBallCurvatureMoment g (Φ p) r ε := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hset : (Φ.symm : M → M) ⁻¹' riemannianBallOf (Diffeomorph.pullbackMetric g Φ) p r =
      riemannianBallOf g (Φ p) r := by
    rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
      ← preimage_riemannianBallOf_pullbackMetricCross]
    ext y
    change Φ (Φ.symm y) ∈ riemannianBallOf g (Φ p) r ↔ y ∈ riemannianBallOf g (Φ p) r
    rw [Φ.apply_symm_apply]
  unfold openBallCurvatureMoment
  have he : MeasurableEmbedding (Φ.symm : M → M) := Φ.symm.toHomeomorph.measurableEmbedding
  rw [riemannianVolumeMeasure_pullback, he.setIntegral_map, hset]
  apply setIntegral_congr_fun
  · exact (isOpen_lt (Geometry.Riemannian.continuous_riemannianEDist g (Φ p))
      continuous_const).measurableSet
  · intro y _
    change riemannNorm (Diffeomorph.pullbackMetric g Φ) (Φ.symm y) ^ (2-ε) = riemannNorm g y ^ (2-ε)
    rw [riemannNorm_eq_order_zero, ← Diffeomorph.pullbackMetricCross_eq_pullbackMetric,
      curvDerivNorm_pullbackMetricCross, Φ.apply_symm_apply, ← riemannNorm_eq_order_zero]

omit [I.Boundaryless] [T2Space (TangentBundle I M)] [ConnectedSpace M] in
/-- In dimension four, metric, volume and curvature scaling leave precisely
the factor q^ε after rescaling a ball of radius r. -/
theorem openBallCurvatureMoment_scale_four (g : SmoothRiemannianMetric I M)
    (hdim : Module.finrank ℝ E = 4) (q : ℝ) (hq : 0 < q) (p : M) (r ε : ℝ) :
    openBallCurvatureMoment (scaleMetric q hq g) p (Real.sqrt q * r) ε =
      q^ε * openBallCurvatureMoment g p r ε := by
  let _ : CompleteSpace E := FiniteDimensional.complete ℝ E
  have hpow (x : M) : riemannNorm (scaleMetric q hq g) x ^ (2-ε) =
      q^(ε-2) * riemannNorm g x ^ (2-ε) := by
    rw [riemannNorm_eq_order_zero, curvDerivNorm_scaleMetric, pow_zero, mul_one,
      ← riemannNorm_eq_order_zero, div_eq_inv_mul, Real.mul_rpow (inv_pos.mpr hq).le
        (show 0 ≤ riemannNorm g x from Real.sqrt_nonneg _), Real.inv_rpow hq.le,
      ← Real.rpow_neg hq.le]
    congr 2
    ring
  unfold openBallCurvatureMoment
  rw [riemannianBallOf_scaleMetric, volume_scaleMetric, Measure.restrict_smul,
    integral_smul_measure, hdim, ENNReal.toReal_pow, ENNReal.toReal_ofReal (Real.sqrt_nonneg q)]
  simp only [hpow, integral_const_mul, smul_eq_mul]
  have hfac : (Real.sqrt q)^4 * q^(ε-2) = q^ε := by
    rw [show (Real.sqrt q)^4 = q^(2:ℝ) by
      rw [Real.rpow_two, show (4:ℕ) = 2*2 by decide, pow_mul, Real.sq_sqrt hq.le],
      ← Real.rpow_add hq]
    congr 1
    ring
  rw [← mul_assoc, hfac]

/-- The unit moving ball centered at the chosen minimum has exactly the
self-similar mass in the time-to-radius substitution. -/
theorem canonical_unit_ball_curvature_moment (hn : normalizedGradientRicciSoliton g f)
    (hdim : Module.finrank ℝ E = 4) (p : M) (hp : IsMinOn (f : M → ℝ) univ p)
    {t : ℝ} (ht : t < 1) (ε : ℝ) :
    openBallCurvatureMoment (scalarCanonicalMetric hn t) p 1 ε =
      (1-t)^ε * openBallCurvatureMoment g p ((1-t)^(-(1/2:ℝ))) ε := by
  have htime : t ∈ canonicalTimeDomain (1:ℝ) := by
    apply mem_canonicalTimeDomain_iff.mpr
    simpa only [one_mul] using sub_pos.mpr ht
  have hq := sub_pos.mpr ht
  have hr : Real.sqrt (1-t) * (1-t)^(-(1/2:ℝ)) = 1 := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add hq, add_neg_cancel, Real.rpow_zero]
  rw [scalarCanonicalMetric, canonicalMetricFamily_eq _ _ _ _ _ htime, canonicalMetric,
    openBallCurvatureMoment_pullback]
  change openBallCurvatureMoment (scaleMetric (1-1*t) _ g) (canonicalPoleDiffeomorph hn t p) 1 ε = _
  rw [canonicalPoleDiffeomorph_fixes_minimum hn p hp]
  have hmetric : scaleMetric (1-1*t) (mem_canonicalTimeDomain_iff.mp htime) g =
      scaleMetric (1-t) hq g := by congr 1; ring
  rw [hmetric]
  exact (congrArg (fun s => openBallCurvatureMoment (scaleMetric (1-t) hq g) p s ε) hr.symm).trans
    (openBallCurvatureMoment_scale_four g hdim _ hq p _ ε)

end RicciFlow.VolumeDichotomy
