/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.SteadyBlowup
import CheegerColdingNaber.Geometry.RicciFlow.SolitonBalls
import CheegerColdingNaber.Geometry.RicciFlow.ParabolicCurvature

/-!
# Backward curvature and metric-ball control for steady blowups

Global canonical drift is uniformly small on bounded rescaled backward intervals.
The actual steady flow is a pullback without a homothety factor. Thus initial
curvature control propagates with the same constant, and earlier-time balls
stay inside buffered initial balls. Source: CFSZ arXiv:1903.09181v2, Section 2.4.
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
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- A steady soliton's initial curvature bound on expanding rescaled balls
persists with the same constant on every fixed backward cylinder. -/
theorem steadyRicciSoliton_eventually_bounded_curvature_on_cylinders
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f 0) (o : M)
    (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) (hlim : Tendsto c atTop atTop)
    (A : ℕ → ℝ) (hA : Tendsto A atTop atTop) {K : ℝ}
    (hcurv : ∀ i, ∀ y ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) (A i),
      Real.sqrt (normSq0S (scaleMetric (c i) (hc i) g) y 4
        (metricRm04 (scaleMetric (c i) (hc i) g) y)) ≤ K)
    {R : ℝ} (hR : 0 ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) R,
      ∀ s ∈ Icc (-T) 0,
        Real.sqrt (normSq0S (scaleMetric (c i) (hc i)
          (canonicalMetricFamily g f 0 hg hsol (s / c i))) x 4
          (metricRm04 (scaleMetric (c i) (hc i)
            (canonicalMetricFamily g f 0 hg hsol (s / c i))) x)) ≤ K := by
  filter_upwards [steadyRicciSoliton_eventually_small_backward_drift g f hg hsol o c hc hlim
    hT (by norm_num : (0 : ℝ) < 1), hA.eventually (eventually_ge_atTop (R + 1))]
    with i hi hAi x hx s hs
  let y := canonicalFlowMap g f 0 hg hsol (canonicalFlowParameter 0 (s / c i)) x
  have hy : y ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) (A i) := by
    have hmove := (hi x s hs).le
    change riemannianEDistOf (scaleMetric (c i) (hc i) g) y x ≤ ENNReal.ofReal 1 at hmove
    have hh := riemannianEDistOf_triangle (scaleMetric (c i) (hc i) g) (p i) x y
    rw [riemannianEDistOf_comm (scaleMetric (c i) (hc i) g) x y] at hh
    apply (hh.trans (add_le_add hx hmove)).trans
    rw [← ENNReal.ofReal_add hR (by norm_num)]
    exact ENNReal.ofReal_le_ofReal hAi
  have hb := hcurv i y hy
  rw [metricRm_norm_scale, canonicalMetricFamily_curvatureNorm_of_nonpos 0
    (by norm_num) hg hsol (div_nonpos_of_nonpos_of_nonneg hs.2 (hc i).le)]
  rw [metricRm_norm_scale] at hb
  simpa only [zero_mul, sub_zero, inv_one, one_mul] using hb

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Fixed earlier-time balls remain in a buffered initial ball, uniformly over
all their centers and a bounded backward interval in the rescaled steady flow. -/
theorem steadyRicciSoliton_eventually_backward_ball_subset
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f 0) (o : M)
    (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) (hlim : Tendsto c atTop atTop)
    {R ρ T : ℝ} (hR : 0 ≤ R) (hρ : 0 ≤ ρ) (hT : 0 ≤ T) :
    ∀ᶠ i in atTop, ∀ x ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) R,
      ∀ s ∈ Icc (-T) 0,
        riemannianClosedBallOf (scaleMetric (c i) (hc i)
          (canonicalMetricFamily g f 0 hg hsol (s / c i))) x ρ ⊆
            riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) (R + ρ + 1) := by
  filter_upwards [steadyRicciSoliton_eventually_small_backward_drift g f hg hsol o c hc hlim
    hT (by norm_num : (0 : ℝ) < 1 / 2)] with i hi x hx s hs y hy
  let g0 := scaleMetric (c i) (hc i) g
  let gt := scaleMetric (c i) (hc i) (canonicalMetricFamily g f 0 hg hsol (s / c i))
  let Φ := canonicalFlowMap g f 0 hg hsol (canonicalFlowParameter 0 (s / c i))
  have hmove (z : M) : (riemannianEDistOf g0 (Φ z) z).toReal ≤ 1 / 2 := by
    have hh := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hi z s hs).le
    norm_num only [ENNReal.toReal_ofReal (by norm_num : (0 : ℝ) ≤ 1 / 2)] at hh
    exact hh
  have hmid : riemannianEDistOf gt x y = riemannianEDistOf g0 (Φ x) (Φ y) := by
    rw [parabolicCanonicalMetric_edist_of_nonpos g f 0 (by norm_num) hg hsol (c i) (hc i)
      (div_nonpos_of_nonpos_of_nonneg hs.2 (hc i).le)]
    simp only [zero_mul, sub_zero, Real.sqrt_one, ENNReal.ofReal_one, one_mul]
    rfl
  have hyR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hy
  rw [ENNReal.toReal_ofReal hρ] at hyR
  change (riemannianEDistOf gt x y).toReal ≤ ρ at hyR
  rw [hmid] at hyR
  have hxR := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
  rw [ENNReal.toReal_ofReal hR] at hxR
  have htri1 := riemannianEDistOf_toReal_triangle g0 x (Φ x) y
    (riemannianEDistOf_ne_top g0 x (Φ x)) (riemannianEDistOf_ne_top g0 (Φ x) y)
  have htri2 := riemannianEDistOf_toReal_triangle g0 (Φ x) (Φ y) y
    (riemannianEDistOf_ne_top g0 (Φ x) (Φ y)) (riemannianEDistOf_ne_top g0 (Φ y) y)
  have htri3 := riemannianEDistOf_toReal_triangle g0 (p i) x y
    (riemannianEDistOf_ne_top g0 (p i) x) (riemannianEDistOf_ne_top g0 x y)
  rw [riemannianEDistOf_comm g0 x (Φ x)] at htri1
  change riemannianEDistOf g0 (p i) y ≤ ENNReal.ofReal _
  rw [← ENNReal.ofReal_toReal (riemannianEDistOf_ne_top g0 (p i) y)]
  apply ENNReal.ofReal_le_ofReal
  have hX := hmove x
  have hY := hmove y
  change (riemannianEDistOf g0 (p i) x).toReal ≤ R at hxR
  linarith
end DifferentialGeometry.PDE.RicciFlow.Soliton
