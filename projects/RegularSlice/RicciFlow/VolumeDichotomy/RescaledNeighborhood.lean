/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarScaleRadius
import DifferentialGeometry.Geometry.Curvature.CurvatureOperator.Derivatives.Scaling

/-! # The fixed two-sided neighborhood at the start of Appendix B -/

noncomputable section
open Set Filter MeasureTheory ProbabilityTheory DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual scalar rescaling G(s)=Q g(s/Q) in Appendix B. -/
def scalarBlowupMetric (hn : normalizedGradientRicciSoliton g f) {Q : ℝ} (hQ : 0 < Q)
    (s : ℝ) : SmoothRiemannianMetric I M :=
  scaleMetric Q hQ (scalarCanonicalMetric hn (s/Q))

theorem scalarBlowupMetric_scalar_one (hn : normalizedGradientRicciSoliton g f) {x : M}
    (hQ : 0 < metricScalarAt g x) :
    metricScalarAt (scalarBlowupMetric hn hQ 0) x = 1 := by
  rw [scalarBlowupMetric, zero_div, metricScalarAt_scaleMetric, scalarCanonicalMetric,
    canonicalMetricFamily_zero, inv_mul_cancel₀ hQ.ne']

omit [I.Boundaryless] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M] in
private theorem scaled_norm (G : SmoothRiemannianMetric I M) {Q : ℝ} (hQ : 0 < Q) (y : M) :
    Real.sqrt (Tensor0SBundle.normSq0S (scaleMetric Q hQ G) y 4
      (metricRm04 (scaleMetric Q hQ G) y)) =
      Real.sqrt (Tensor0SBundle.normSq0S G y 4 (metricRm04 G y)) / Q := by
  convert! CheegerGromovCompactness.curvDerivNorm_scaleMetric G Q hQ 0 y using 1
  simp only [pow_zero, mul_one]
  rfl

/-- A scalar-scale curvature cylinder becomes a fixed-radius cylinder in the
rescaled flow. Both time directions are present. -/
theorem scalarBlowupMetric_curvature_bound (hn : normalizedGradientRicciSoliton g f)
    {Q c : ℝ} (hQ : 0 < Q) (hc : 0 < c) {x : M}
    (hwidth : (c / Real.sqrt Q) ^ 2 ≤ 1 / 4)
    (hC : AdmissibleCurvatureCylinderAt hn 0 x (c / Real.sqrt Q)) :
    ∀ s ∈ Icc (-c^2) (c^2), ∀ y ∈ riemannianBallOf (scalarBlowupMetric hn hQ 0) x c,
      Real.sqrt (Tensor0SBundle.normSq0S (scalarBlowupMetric hn hQ s) y 4
        (metricRm04 (scalarBlowupMetric hn hQ s) y)) ≤ (c⁻¹)^2 := by
  intro s hs y hy
  have hr := Real.sqrt_pos.mpr hQ
  have hratio : (c / Real.sqrt Q)^2 = c^2/Q := by rw [div_pow, Real.sq_sqrt hQ.le]
  rw [hratio] at hwidth
  have hstime := div_le_div_of_nonneg_right hs.2 hQ.le
  have hb : y ∈ riemannianBallOf (scalarCanonicalMetric hn 0) x (c / Real.sqrt Q) := by
    rw [← riemannianBallOf_scaleMetric Q hQ, show Real.sqrt Q * (c / Real.sqrt Q) = c by field_simp]
    simpa only [scalarBlowupMetric, zero_div] using hy
  have hh := hC.2 (s/Q) (by rw [zero_sub, hratio, ← neg_div]; gcongr; exact hs.1)
    (by rw [zero_add, hratio]; exact hstime) (by linarith) y hb
  rw [scalarBlowupMetric, scaled_norm]
  apply (div_le_iff₀ hQ).2
  exact hh.trans_eq (by rw [inv_div, div_pow, Real.sq_sqrt hQ.le]; field_simp)

private theorem reference_zero (hn : normalizedGradientRicciSoliton g f) (x : M) :
    canonicalReferencePoint hn 0 x = x := by
  rw [canonicalReferencePoint, canonicalFlowParameter_zero, canonicalFlowMap_zero]
  rfl

/-- One radius works on both sides of zero for every sufficiently large
index of every escaping sequence in the rank-one proposition. -/
theorem fixed_rescaled_neighborhood_of_zero_avr
    (hn : normalizedGradientRicciSoliton g f) (hdim : Module.finrank ℝ E = 4)
    {o : M} (hzero : BallVolumeRatioLimit g o 0)
    (κ : M → Kernel ℝ M) [∀ x, IsMarkovKernel (κ x)]
    (hcompare : PositiveSourceDuhamelComparisonStatement hn (fun x t => κ x t))
    (hreg : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧ LiWangRegularityStatement hn (fun x t => κ x t) ε)
    (hexclude : ZeroAVRCylinderExclusionStatement hn) :
    ∃ c : ℝ, 0 < c ∧ ∀ xs : ℕ → M, Tendsto (fun i => f (xs i)) atTop atTop →
      Tendsto (fun i => metricScalarAt g (xs i) / f (xs i)) atTop (𝓝 0) →
      ∀ᶠ i in atTop, ∃ hQ : 0 < metricScalarAt g (xs i),
        metricScalarAt (scalarBlowupMetric hn hQ 0) (xs i) = 1 ∧
        ∀ s ∈ Icc (-c^2) (c^2), ∀ y ∈ riemannianBallOf (scalarBlowupMetric hn hQ 0) (xs i) c,
          Real.sqrt (Tensor0SBundle.normSq0S (scalarBlowupMetric hn hQ s) y 4
            (metricRm04 (scalarBlowupMetric hn hQ s) y)) ≤ (c⁻¹)^2 := by
  obtain ⟨m, A, σ, c, hm, hA, hσ, hc, hlow, hregion⟩ :=
    zero_avr_scalar_scale_cylinders hn hdim hzero κ hcompare hreg hexclude
  refine ⟨c, hc, ?_⟩
  intro xs hf hq
  filter_upwards [hf.eventually_ge_atTop A, hq.eventually (gt_mem_nhds hσ)] with i hi hratio
  have hs := (div_lt_iff₀ (hA.trans_le hi)).1 hratio
  have hh := hregion 0 (xs i) zero_lt_one
  simp only [reference_zero] at hh
  obtain ⟨hQ, hw, hC⟩ := hh hi hs.le
  simp only [scalarCanonicalScalar, scalarCanonicalMetric, canonicalMetricFamily_zero,
    sub_zero] at hQ hw hC
  exact ⟨hQ, scalarBlowupMetric_scalar_one hn hQ,
    scalarBlowupMetric_curvature_bound hn hQ hc hw hC⟩

end RicciFlow.VolumeDichotomy
