/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.Endpoint
import RicciFlow.VolumeDichotomy.GaussianExhaustion

/-! # Integrability of the calibration terms from the scalar moment -/

noncomputable section
open Bundle Manifold Set MeasureTheory Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [I.Boundaryless] in
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Metric local Lipschitz continuity gives continuity in the manifold topology. -/
theorem RiemannianLocallyLipschitz.continuous {F : M → ℝ} (h : RiemannianLocallyLipschitz g F) :
    Continuous F := by
  let : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  let : IsContinuousRiemannianBundle E (TangentSpace I : M → Type _) :=
    ⟨g.inner, g.contMDiff.continuous, fun _ _ _ => rfl⟩
  let : LocallyCompactSpace M := Manifold.locallyCompact_of_finiteDimensional (M := M) I
  let : PseudoEMetricSpace M := .ofRiemannianMetric I M
  apply continuous_iff_continuousAt.2
  intro x
  obtain ⟨K, U, hU, hK⟩ := h x
  exact ((show LipschitzOnWith K F U from fun y hy z hz => hK y hy z hz).continuousOn
    x (mem_of_mem_nhds hU)).continuousAt hU

private theorem potential_mul_weight_le {X : Type*} (f : X → ℝ) {t : ℝ}
    (ht : 0 < t) (x : X) :
    f x * gaussianWeight f t x ≤ (2*t) * gaussianWeight f (2*t) x := by
  have he : -f x / t = -f x/(2*t) + -f x/(2*t) := by field_simp; ring
  have h := Real.add_one_le_exp (f x/(2*t))
  have hle : f x/(2*t) ≤ Real.exp (f x/(2*t)) := by linarith
  have hpos : 0 < 2*t := by positivity
  have hmul := mul_le_mul_of_nonneg_right ((div_le_iff₀ hpos).1 hle)
    (Real.exp_pos (-f x/(2*t))).le
  have hc : Real.exp (f x/(2*t)) * Real.exp (-f x/(2*t)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  unfold gaussianWeight
  rw [he, Real.exp_add, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
  nlinarith [congrArg (fun v : ℝ => v*(2*t)) hc]

/-- All four Bochner integrability clauses of the manuscript calibration
follow from its weight bounds, the scalar floor and the single-slice moment. -/
theorem calibration_integrability_of_weightBounds (hn : normalizedGradientRicciSoliton g f)
    (hLW : LiWangMomentStatement g f) {m : ℝ} (hm : 0 < m) (hlow : ∀ x, m ≤ metricScalarAt g x)
    {F : M → ℝ} (hFcont : Continuous F) {p c C : ℝ} (hw : WeightBounds (metricScalarAt g) F p c C)
    {T : ℝ} (hT : 1 ≤ T) :
    let μ := riemannianVolumeMeasure I M g
    let w := gaussianWeight (f : M → ℝ) T
    Integrable (fun x => F x*w x) μ ∧
    Integrable (fun x => F x*gaussianTranspose (f : M → ℝ) (metricScalarAt g) T x) μ ∧
    Integrable (fun x => metricScalarAt g x*F x*w x) μ ∧
    Integrable (fun x => f x*F x*w x) μ := by
  let μ := riemannianVolumeMeasure I M g
  let S := metricScalarAt g
  let w := gaussianWeight (f : M → ℝ)
  have hf := normalizedGradientRicciSoliton_potential_nonneg hn
  have hS (x : M) : 0 ≤ S x := hm.le.trans (hlow x)
  have hF (x : M) : 0 ≤ F x := hw.c_pos.le.trans (hw.lower x)
  have hSc : Continuous S := (metricScalar_smooth g).continuous
  have hfc := f.contMDiff.continuous
  have hwc (t : ℝ) : Continuous (w t) := Real.continuous_exp.comp (hfc.neg.div_const _)
  have hwp (t : ℝ) (x : M) : 0 < w t x := Real.exp_pos _
  let ε := p/2
  have hε : 0 < ε := half_pos hw.p_pos
  have hεp : ε < p := half_lt_self hw.p_pos
  have hε1 := hεp.trans hw.p_lt_one
  obtain ⟨L, hL, hsub⟩ := hLW ε hε hε1
  obtain ⟨B, _, hg⟩ := gaussian_moment_of_sublevel_moment μ (f : M → ℝ)
    (fun x => S x ^ (2-ε)) hfc.measurable hf (fun x => Real.rpow_nonneg (hS x) _)
    hε hε1 hL hsub
  obtain ⟨K, hK, hdom⟩ := scalar_weight_le_moment S F hw hm hlow hεp
  have hSF (t : ℝ) (ht : 1 ≤ t) : Integrable (fun x => S x*F x*w t x) μ := by
    apply ((hg t ht).1.const_mul K).mono' ((hSc.mul hFcont).mul (hwc t)).aestronglyMeasurable
    filter_upwards with x
    change ‖S x*F x*w t x‖ ≤ K*(S x^(2-ε)*w t x)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hS x) (hF x)) (hwp t x).le)]
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right (hdom x) (hwp t x).le
  have hFw (t : ℝ) (ht : 1 ≤ t) : Integrable (fun x => F x*w t x) μ := by
    apply ((hSF t ht).const_mul m⁻¹).mono' (hFcont.mul (hwc t)).aestronglyMeasurable
    filter_upwards with x
    change ‖F x*w t x‖ ≤ m⁻¹*(S x*F x*w t x)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hF x) (hwp t x).le)]
    calc
      _ = m⁻¹*(m*(F x*w t x)) := by rw [← mul_assoc, inv_mul_cancel₀ hm.ne', one_mul]
      _ ≤ _ := by
        rw [mul_assoc (S x)]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hlow x)
          (mul_nonneg (hF x) (hwp t x).le)) (inv_nonneg.mpr hm.le)
  have htpos : 0 < T := zero_lt_one.trans_le hT
  have hfF : Integrable (fun x => f x*F x*w T x) μ := by
    apply ((hFw (2*T) (by linarith)).const_mul (2*T)).mono'
      ((hfc.mul hFcont).mul (hwc T)).aestronglyMeasurable
    filter_upwards with x
    change ‖f x*F x*w T x‖ ≤ (2*T)*(F x*w (2*T) x)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (hf x) (hF x)) (hwp T x).le)]
    have hh := mul_le_mul_of_nonneg_right (potential_mul_weight_le (f : M → ℝ) htpos x) (hF x)
    simpa only [w, mul_assoc, mul_left_comm, mul_comm] using hh
  exact ⟨hFw T hT, integrable_gaussianTranspose_of_weighted_moments μ (f : M → ℝ) S F T
    (hFw T hT) hfF (hSF T hT), hSF T hT, hfF⟩

/-- To produce the calibration it suffices to construct one weight with the
pointwise bounds and the signed transpose estimate. -/
theorem calibration_of_pairing_bound (hn : normalizedGradientRicciSoliton g f)
    (hLW : LiWangMomentStatement g f) {m : ℝ} (hm : 0 < m) (hlow : ∀ x, m ≤ metricScalarAt g x)
    {F : M → ℝ} (hLip : RiemannianLocallyLipschitz g F)
    {p η c C T₀ : ℝ} (hw : WeightBounds (metricScalarAt g) F p c C)
    (hη : 0 < η) (hη1 : η < 1) (hT₀ : 4 ≤ T₀)
    (hpair : ∀ T : ℝ, T₀ ≤ T →
      transposePairing (riemannianVolumeMeasure I M g) (f : M → ℝ) (metricScalarAt g) F T ≤
        C * T^(1-η)) : CalibrationStatement g f := by
  refine ⟨F, hLip, p, η, c, C, T₀, hw, hη, hη1, hT₀, ?_⟩
  intro T hT
  obtain ⟨h₁, h₂, h₃, h₄⟩ := calibration_integrability_of_weightBounds hn hLW hm hlow
    hLip.continuous hw (T := T) (by linarith)
  exact ⟨h₁, h₂, h₃, h₄, hpair T hT⟩

end RicciFlow.VolumeDichotomy
