/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.SolitonBlowup
import CheegerColdingNaber.Geometry.Curvature.Scaling
import DifferentialGeometry.Geometry.Flow.RicciFlow.Soliton.CanonicalCurvatureBounds

/-!
# Curvature on backward shrinking-soliton cylinders

Initial spatial curvature bounds on expanding rescaled balls propagate to every
fixed backward cylinder. The maps, curvature tensor and metric are canonical.
The parabolically rescaled family satisfies the actual Ricci-flow PDE.
Source: CFSZ arXiv v2, Section 2.5, equation (5) and Proposition 8.
-/

noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry Curvature Operator
open DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- The actual canonical curvature norm transforms by the reciprocal metric scale
and evaluation at the actual canonical flow map. -/
theorem canonicalMetricFamily_curvatureNorm_of_nonpos
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (σ : ℝ) (hσ : 0 ≤ σ) (hg : RiemannianMetricComplete g)
    (hsol : gradientRicciSoliton g f σ) {t : ℝ} (ht : t ≤ 0) (x : M) :
    Real.sqrt (normSq0S (canonicalMetricFamily g f σ hg hsol t) x 4
      (metricRm04 (canonicalMetricFamily g f σ hg hsol t) x)) =
      (1 - σ * t)⁻¹ * Real.sqrt (normSq0S g
        (canonicalFlowMap g f σ hg hsol (canonicalFlowParameter σ t) x) 4
        (metricRm04 g (canonicalFlowMap g f σ hg hsol (canonicalFlowParameter σ t) x))) := by
  have hscale : 0 < 1 - σ * t := by
    have := mul_nonpos_of_nonneg_of_nonpos hσ ht
    linarith
  have hdomain := mem_canonicalTimeDomain_iff.mpr hscale
  rw [canonicalMetricFamily_eq g f σ hg hsol hdomain]
  change Real.sqrt (normSq0S (canonicalMetric g f σ hg hsol hdomain) x 4
    (metricRm04At (canonicalMetric g f σ hg hsol hdomain) x)) = _
  rw [canonicalMetric_riemannNormSq, Real.sqrt_mul (sq_nonneg _),
    Real.sqrt_sq (inv_nonneg.mpr hscale.le), canonicalFlowDiffeomorph_apply]
  rfl

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A fixed curvature bound on expanding initial rescaled balls gives the same
bound on each fixed backward cylinder under the superquadratic growth-ratio hypothesis. -/
theorem normalizedShrinker_eventually_bounded_curvature_on_cylinders
    {g : SmoothRiemannianMetric I M} {f : C^∞⟮I, M; ℝ⟯}
    (h : normalizedGradientRicciSoliton g f) (o : M)
    (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hbase : Tendsto (fun i => ((riemannianEDistOf g o (p i)).toReal + 1) ^ 2 / c i)
      atTop (𝓝 0)) (A : ℕ → ℝ) (hA : Tendsto A atTop atTop)
    {K : ℝ} (hK : 0 ≤ K)
    (hcurv : ∀ i, ∀ y ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) (A i),
      Real.sqrt (normSq0S (scaleMetric (c i) (hc i) g) y 4
        (metricRm04 (scaleMetric (c i) (hc i) g) y)) ≤ K)
    {R : ℝ} (hR : 0 ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) R,
      ∀ s ∈ Icc (-T) 0,
        Real.sqrt (normSq0S (scaleMetric (c i) (hc i)
          (canonicalMetricFamily g f 1 h.1 h.2.1 (s / c i))) x 4
          (metricRm04 (scaleMetric (c i) (hc i)
            (canonicalMetricFamily g f 1 h.1 h.2.1 (s / c i))) x)) ≤ K := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  filter_upwards [normalizedShrinker_eventually_small_backward_drift h o p c hc hbase
    hR hT (by norm_num : (0 : ℝ) < 1), hA.eventually (eventually_ge_atTop (R + 1))]
    with i hi hAi x hx s hs
  let y := canonicalFlowMap g f 1 h.1 h.2.1 (canonicalFlowParameter 1 (s / c i)) x
  have hy : y ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) (A i) := by
    have hmove := (hi x hx s hs).le
    change riemannianEDistOf (scaleMetric (c i) (hc i) g) y x ≤ ENNReal.ofReal 1 at hmove
    have hh := riemannianEDistOf_triangle (scaleMetric (c i) (hc i) g) (p i) x y
    rw [riemannianEDistOf_comm (scaleMetric (c i) (hc i) g) x y] at hh
    apply (hh.trans (add_le_add hx hmove)).trans
    rw [← ENNReal.ofReal_add hR (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hAi
  have hbound := hcurv i y hy
  have ht : s / c i ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs.2 (hc i).le
  have hscale : 0 < 1 - 1 * (s / c i) := by linarith
  have hinv : (1 - 1 * (s / c i))⁻¹ ≤ 1 := (inv_le_one₀ hscale).mpr (by linarith)
  rw [metricRm_norm_scale, canonicalMetricFamily_curvatureNorm_of_nonpos 1
    (by norm_num) h.1 h.2.1 ht]
  rw [metricRm_norm_scale] at hbound
  change (c i)⁻¹ * ((1 - 1 * (s / c i))⁻¹ * Real.sqrt
    (normSq0S g y 4 (metricRm04 g y))) ≤ K
  calc
    _ = (1 - 1 * (s / c i))⁻¹ * ((c i)⁻¹ *
        Real.sqrt (normSq0S g y 4 (metricRm04 g y))) := by ring
    _ ≤ (1 - 1 * (s / c i))⁻¹ * K :=
      mul_le_mul_of_nonneg_left hbound (inv_nonneg.mpr hscale.le)
    _ ≤ K := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hinv hK
end DifferentialGeometry.PDE.RicciFlow.Soliton

namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry Curvature Operator
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

/-- Positive parabolic rescaling of the actual canonical steady or shrinking
metric satisfies the Ricci-flow equation at every nonpositive rescaled time. -/
theorem parabolicCanonicalMetric_ricciFlow_of_nonpos
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (σ : ℝ) (hσ : 0 ≤ σ) (hg : RiemannianMetricComplete g)
    (hsol : gradientRicciSoliton g f σ) (c : ℝ) (hc : 0 < c)
    {s : ℝ} (hs : s ≤ 0) (x : M) (v w : TangentSpace I x) :
    HasDerivAt (fun t => (scaleMetric c hc
      (canonicalMetricFamily g f σ hg hsol (t / c))).inner x v w)
      ((-2 : ℝ) * ricciTensor (scaleMetric c hc
        (canonicalMetricFamily g f σ hg hsol (s / c))) x v w) s := by
  have ht : s / c ≤ 0 := div_nonpos_of_nonpos_of_nonneg hs hc.le
  have hdomain : s / c ∈ canonicalTimeDomain σ := by
    apply mem_canonicalTimeDomain_iff.mpr
    have := mul_nonpos_of_nonneg_of_nonpos hσ ht
    linarith
  have hd := canonicalMetricFamily_ricciFlow g f σ hg hsol hdomain x v w
  have htime : HasDerivAt (fun t : ℝ => t / c) (1 / c) s :=
    (hasDerivAt_id s).div_const c
  have hh := (hd.comp s htime).const_mul c
  have hconst : c * ((-2 * ricciTensor
      (canonicalMetricFamily g f σ hg hsol (s / c)) x v w) * (1 / c)) =
      -2 * ricciTensor (canonicalMetricFamily g f σ hg hsol (s / c)) x v w := by
    field_simp
  rw [hconst] at hh
  rw [ricciTensor_scaleMetric]
  exact hh
end DifferentialGeometry.PDE.RicciFlow.Soliton
