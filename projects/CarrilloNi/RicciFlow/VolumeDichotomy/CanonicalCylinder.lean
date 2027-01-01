/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.ScalarRegularity
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.CanonicalCurvatureBounds
import DifferentialGeometry.Geometry.Metric.PullbackCompleteness

/-! # Transport of two-sided curvature cylinders on the canonical flow -/

noncomputable section
open Set DifferentialGeometry Manifold
open DifferentialGeometry.Geometry DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Analysis.ODE
open DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology

namespace RicciFlow.VolumeDichotomy
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]
  {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}

/-- The point corresponding to x on the reference shrinker at time zero. -/
def canonicalReferencePoint (hn : normalizedGradientRicciSoliton g f) (t : ℝ) (x : M) : M :=
  canonicalFlowMap g f 1 hn.1 hn.2.1 (canonicalFlowParameter 1 t) x

/-- The spatial ball uses the pole-time metric, and the closed time window
is intersected with the time domain of the canonical flow. -/
def AdmissibleCurvatureCylinderAt (hn : normalizedGradientRicciSoliton g f)
    (t : ℝ) (x : M) (ρ : ℝ) : Prop :=
  0 < ρ ∧ ∀ s : ℝ, t - ρ^2 ≤ s → s ≤ t + ρ^2 → s < 1 →
    ∀ y ∈ riemannianBallOf (scalarCanonicalMetric hn t) x ρ,
      Real.sqrt (Tensor0SBundle.normSq0S (scalarCanonicalMetric hn s) y 4
        (metricRm04 (scalarCanonicalMetric hn s) y)) ≤ (ρ⁻¹)^2

/-- Two-sided curvature radius as an extended nonnegative real. An unbounded
family of admissible radii has infinite radius. -/
def parabolicCurvatureRadius (hn : normalizedGradientRicciSoliton g f)
    (t : ℝ) (x : M) : ENNReal :=
  ⨆ ρ : ℝ, ⨆ _ : AdmissibleCurvatureCylinderAt hn t x ρ, ENNReal.ofReal ρ

/-- Every witnessed spacetime cylinder gives a lower bound for the supremum. -/
theorem AdmissibleCurvatureCylinderAt.le_parabolicCurvatureRadius
    {hn : normalizedGradientRicciSoliton g f} {t : ℝ} {x : M} {ρ : ℝ}
    (h : AdmissibleCurvatureCylinderAt hn t x ρ) :
    ENNReal.ofReal ρ ≤ parabolicCurvatureRadius hn t x :=
  le_iSup_of_le ρ (le_iSup_of_le h le_rfl)

private theorem time_mem {t : ℝ} (ht : t < 1) : t ∈ canonicalTimeDomain 1 := by
  rw [mem_canonicalTimeDomain_iff]
  linarith

theorem canonicalReferencePoint_compose (hn : normalizedGradientRicciSoliton g f)
    {t u : ℝ} (ht : t < 1) (hu : u < 1) (y : M) :
    canonicalReferencePoint hn (t+(1-t)*u) y =
      canonicalReferencePoint hn u (canonicalReferencePoint hn t y) := by
  have hfactor : 1 - (t+(1-t)*u) = (1-t)*(1-u) := by ring
  have hparam : canonicalFlowParameter 1 (t+(1-t)*u) =
      canonicalFlowParameter 1 t + canonicalFlowParameter 1 u := by
    simp only [canonicalFlowParameter, one_ne_zero, ↓reduceIte, one_mul, div_one, hfactor,
      Real.log_mul (by linarith : 1-t ≠ 0) (by linarith : 1-u ≠ 0), neg_add]
  dsimp only [canonicalReferencePoint]
  rw [hparam]
  unfold canonicalFlowMap
  apply curveAt_add
  exact (gradFun_contMDiff_total_section (I := I) g f.contMDiff).of_le (by norm_num)

/-- Distances on the pole slice scale by the square root of the homothety. -/
theorem canonicalReferencePoint_ball (hn : normalizedGradientRicciSoliton g f)
    {t : ℝ} (ht : t < 1) (x y : M) (ρ : ℝ) :
    y ∈ riemannianBallOf (scalarCanonicalMetric hn t) x (Real.sqrt (1-t)*ρ) ↔
      canonicalReferencePoint hn t y ∈ riemannianBallOf g (canonicalReferencePoint hn t x) ρ := by
  rw [scalarCanonicalMetric, canonicalMetricFamily_eq _ _ _ _ _ (time_mem ht)]
  unfold canonicalMetric
  rw [← Diffeomorph.pullbackMetricCross_eq_pullbackMetric]
  change riemannianEDistOf _ x y < _ ↔ _
  rw [riemannianEDistOf_pullbackMetricCross]
  simp only [one_mul]
  change (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 (canonicalFlowParameter 1 t) y) ∈
    riemannianBallOf (scaleMetric (1-t) (by linarith) g)
      (canonicalFlowDiffeomorph g f 1 hn.1 hn.2.1 (canonicalFlowParameter 1 t) x)
      (Real.sqrt (1-t)*ρ) ↔ _
  rw [riemannianBallOf_scaleMetric]
  simp only [canonicalReferencePoint, canonicalFlowDiffeomorph_apply]

theorem scalarCanonicalScalar_reference (hn : normalizedGradientRicciSoliton g f)
    {t : ℝ} (ht : t < 1) (x : M) :
    scalarCanonicalScalar hn t x = (1-t)⁻¹ * metricScalarAt g (canonicalReferencePoint hn t x) := by
  rw [scalarCanonicalScalar, scalarCanonicalMetric,
    canonicalMetricFamily_eq _ _ _ _ _ (time_mem ht),
    canonicalMetric_scalar, one_mul]
  rfl

private def curvatureNorm (G : SmoothRiemannianMetric I M) (y : M) : ℝ :=
  Real.sqrt (Tensor0SBundle.normSq0S G y 4 (metricRm04 G y))

private theorem curvatureNorm_reference (hn : normalizedGradientRicciSoliton g f)
    {t : ℝ} (ht : t < 1) (y : M) :
    curvatureNorm (scalarCanonicalMetric hn t) y =
      (1-t)⁻¹ * curvatureNorm g (canonicalReferencePoint hn t y) := by
  unfold curvatureNorm
  rw [scalarCanonicalMetric, canonicalMetricFamily_eq _ _ _ _ _ (time_mem ht)]
  change Real.sqrt (Tensor0SBundle.normSq0S _ y 4 (metricRm04At _ y)) = _
  rw [canonicalMetric_riemannNormSq, one_mul, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr (by linarith)), canonicalFlowDiffeomorph_apply]
  rfl

/-- Parabolic rescaling transports a whole two-sided cylinder, including its
spatial ball, its extinction cutoff, and the curvature bound at every point. -/
theorem admissibleCurvatureCylinderAt_of_reference (hn : normalizedGradientRicciSoliton g f)
    {t : ℝ} (ht : t < 1) {x : M} {ρ : ℝ}
    (hc : AdmissibleCurvatureCylinder hn (canonicalReferencePoint hn t x) ρ) :
    AdmissibleCurvatureCylinderAt hn t x (Real.sqrt (1-t)*ρ) := by
  have hq : 0 < 1-t := by linarith
  have hroot := Real.sqrt_pos.2 hq
  refine ⟨mul_pos hroot hc.1, ?_⟩
  intro s hslo hshi hs y hy
  let u := (s-t)/(1-t)
  have hu : u < 1 := (div_lt_iff₀ hq).2 (by linarith)
  have hs' : t+(1-t)*u=s := by dsimp [u]; field_simp; ring
  have hlo : -ρ^2 ≤ u := by
    apply (le_div_iff₀ hq).2
    rw [mul_pow, Real.sq_sqrt hq.le] at hslo
    linarith
  have hhi : u ≤ ρ^2 := by
    apply (div_le_iff₀ hq).2
    rw [mul_pow, Real.sq_sqrt hq.le] at hshi
    linarith
  have hslice := hc.2 u hlo hhi hu _ ((canonicalReferencePoint_ball hn ht x y ρ).mp hy)
  change curvatureNorm (scalarCanonicalMetric hn u) (canonicalReferencePoint hn t y) ≤ _ at hslice
  change curvatureNorm (scalarCanonicalMetric hn s) y ≤ _
  have htransport : curvatureNorm (scalarCanonicalMetric hn s) y =
      (1-t)⁻¹ * curvatureNorm (scalarCanonicalMetric hn u) (canonicalReferencePoint hn t y) := by
    rw [curvatureNorm_reference hn hs, curvatureNorm_reference hn hu,
      ← canonicalReferencePoint_compose hn ht hu, hs']
    have hfac : 1-s=(1-t)*(1-u) := by linarith [hs']
    rw [hfac, mul_inv_rev]
    ring
  rw [htransport]
  apply (mul_le_mul_of_nonneg_left hslice (inv_nonneg.mpr hq.le)).trans_eq
  simp only [mul_inv_rev, mul_pow, inv_pow, Real.sq_sqrt hq.le]
  ring

/-- A reference radius proportional to the reciprocal square root of scalar
curvature becomes the same scalar-normalized radius on every canonical slice. -/
theorem admissible_scalar_radius_at_of_reference (hn : normalizedGradientRicciSoliton g f)
    {t : ℝ} (ht : t < 1) {x : M} {k : ℝ}
    (hc : AdmissibleCurvatureCylinder hn (canonicalReferencePoint hn t x)
      (k / Real.sqrt (metricScalarAt g (canonicalReferencePoint hn t x)))) :
    AdmissibleCurvatureCylinderAt hn t x (k / Real.sqrt (scalarCanonicalScalar hn t x)) := by
  have hh := admissibleCurvatureCylinderAt_of_reference hn ht hc
  rw [scalarCanonicalScalar_reference hn ht, Real.sqrt_mul (inv_nonneg.mpr (by linarith)),
    Real.sqrt_inv]
  convert hh using 1
  rw [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

end RicciFlow.VolumeDichotomy
