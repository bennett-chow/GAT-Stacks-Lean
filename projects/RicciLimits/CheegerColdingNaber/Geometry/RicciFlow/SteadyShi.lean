/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.SteadyCylinders
import DifferentialGeometry.Geometry.Flow.RicciFlow.Estimates.Shi.Derivatives.TerminalFromJets
import DifferentialGeometry.Geometry.Flow.RicciFlow.Scaling.Parabolic

/-!
# Terminal curvature derivative bounds for steady blowups

Actual canonical rescaled flows, controlled backward balls and complete earlier
time slices allow local Shi estimates on unit intervals ending at every s ≤ 0.
All derivative orders are bounded uniformly on fixed initial balls and backward
intervals. The result includes time zero. Sources: CFSZ arXiv:1903.09181v2,
Section 2.4; Chow et al., Part II, MSM144/tex/chapters/chapter14.tex,
Theorem `notes_and_commentary:lbl550`.
-/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.PDE.RicciFlow.Soliton
open DifferentialGeometry.Geometry Curvature Operator
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Tensor0SBundle
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M] [ConnectedSpace M]

attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace in
/-- Local spatial curvature control on expanding rescaled balls supplies uniform
bounds for every curvature derivative on each fixed backward cylinder. -/
theorem steadyRicciSoliton_eventually_bounded_curvature_derivatives
    (g : SmoothRiemannianMetric I M) (f : C^∞⟮I, M; ℝ⟯)
    (hg : RiemannianMetricComplete g) (hsol : gradientRicciSoliton g f 0)
    (hdim : 2 ≤ Module.finrank ℝ E) (o : M)
    (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hlim : Tendsto c atTop atTop) (A : ℕ → ℝ) (hA : Tendsto A atTop atTop)
    {K : ℝ} (hK : 0 < K)
    (hcurv : ∀ i, ∀ y ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) (A i),
      Real.sqrt (normSq0S (scaleMetric (c i) (hc i) g) y 4
        (metricRm04 (scaleMetric (c i) (hc i) g) y)) ≤ K)
    (m : ℕ) {R : ℝ} (hR : 0 ≤ R) {T : ℝ} (hT : 0 ≤ T) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ i in atTop,
      ∀ x ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) R,
      ∀ s ∈ Icc (-T) 0,
        curvDerivNorm m (scaleMetric (c i) (hc i)
          (canonicalMetricFamily g f 0 hg hsol (s / c i))) x ≤ C := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  let D := RealTimeInterval.infiniteClosed 0 0 le_rfl
  let S₀ := canonicalSolutionOn g f 0 hg hsol D
  have hD : D.carrier ⊆ canonicalTimeDomain 0 := by
    intro _t _ht
    apply mem_canonicalTimeDomain_iff.mpr
    norm_num
  have hS₀ : IsSolutionOn S₀ := canonicalSolutionOn_isSolutionOn g f 0 hg hsol D hD
  refine ⟨shiLocalUniformBound (Module.finrank ℝ E) m K (Real.sqrt K) * K,
    mul_nonneg (shiLocalUniformBound_nonneg _ _ _ _) hK.le, ?_⟩
  filter_upwards [steadyRicciSoliton_eventually_bounded_curvature_on_cylinders
    g f hg hsol o p c hc hlim A hA hcurv (by linarith : 0 ≤ R + 2)
      (by linarith : 0 ≤ T + 1),
    steadyRicciSoliton_eventually_backward_ball_subset g f hg hsol o p c hc hlim hR
      (by norm_num : (0 : ℝ) ≤ 1) (by linarith : 0 ≤ T + 1)] with i hi hballs
  let S₁ := parabolicSolution S₀ 0 (c i) (hc i) (by change (0 : ℝ) ≤ 0; exact le_rfl)
  let S := S₁.timeRestrict D
  have hS : IsSolutionOn S := by
    apply isSolutionOn_timeRestrict (parabolicSolution_isSolutionOn S₀ hS₀ 0 (c i) (hc i) _)
    · intro t ht
      change 0 + t / c i ≤ 0
      simpa only [zero_add] using div_nonpos_of_nonpos_of_nonneg ht (hc i).le
    · intro t ht
      change 0 + t / c i < 0
      simpa only [zero_add] using div_neg_of_neg_of_pos ht (hc i)
  have hmetric (t : ℝ) : S.base.metric t = scaleMetric (c i) (hc i)
      (canonicalMetricFamily g f 0 hg hsol (t / c i)) := by
    change scaleMetric (c i) (hc i) (canonicalMetricFamily g f 0 hg hsol (0 + t / c i)) = _
    rw [zero_add]
  intro x hx s hs
  have hminus : s - 1 ∈ Icc (-(T + 1)) 0 := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hcomplete : RiemannianMetricComplete (S.base.metric (s - 1)) := by
    rw [hmetric]
    apply RiemannianMetricComplete.scaleMetric
    exact canonicalMetricFamily_complete g f 0 hg hsol
      (hD (div_nonpos_of_nonpos_of_nonneg hminus.2 (hc i).le))
  have hball : IsCompact {y : M | riemannianEDistOf (S.base.metric (s - 1)) x y ≤
      ENNReal.ofReal (Real.sqrt K / Real.sqrt K)} := by
    exact hcomplete.closedEBall_isCompact x _
  have hbound : ∀ t ∈ Icc (s - 1) s, ∀ y : M,
      riemannianEDistOf (S.base.metric (s - 1)) x y ≤
        ENNReal.ofReal (Real.sqrt K / Real.sqrt K) →
      curvDerivNormSq 0 (S.base.metric t) y ≤ K ^ 2 := by
    intro t ht y hy
    rw [div_self (Real.sqrt_pos.mpr hK).ne', hmetric] at hy
    have hy' := hballs x hx (s - 1) hminus hy
    have hy'' : y ∈ riemannianClosedBallOf (scaleMetric (c i) (hc i) g) (p i) (R + 2) := by
      simpa only [show R + 1 + 1 = R + 2 by ring] using hy'
    have hh := hi y hy'' t ⟨by linarith [ht.1, hs.1], ht.2.trans hs.2⟩
    rw [hmetric]
    change normSq0S (scaleMetric (c i) (hc i)
      (canonicalMetricFamily g f 0 hg hsol (t / c i))) y 4
      (metricRm04 (scaleMetric (c i) (hc i)
        (canonicalMetricFamily g f 0 hg hsol (t / c i))) y) ≤ K ^ 2
    have hsq := Real.sq_sqrt (normSq0S_nonneg
      (scaleMetric (c i) (hc i) (canonicalMetricFamily g f 0 hg hsol (t / c i))) y 4
        (metricRm04 (scaleMetric (c i) (hc i)
        (canonicalMetricFamily g f 0 hg hsol (t / c i))) y))
    have hn := Real.sqrt_nonneg (normSq0S
      (scaleMetric (c i) (hc i) (canonicalMetricFamily g f 0 hg hsol (t / c i))) y 4
      (metricRm04 (scaleMetric (c i) (hc i)
        (canonicalMetricFamily g f 0 hg hsol (t / c i))) y))
    nlinarith
  have hh := Perelman.KappaSolutions.shi_local_curvDerivNorm_terminal_of_solution_jets
    S hS hdim (by linarith : s - 1 < s) hK (Real.sqrt_pos.mpr hK)
    (fun t ht => ht.2.trans hs.2)
    (fun t ht => ht.2.trans_le hs.2) x hball hbound m s ⟨by linarith, le_rfl⟩ x
    (by rw [riemannianEDistOf_self]; exact bot_le)
  rw [hmetric] at hh
  simpa only [sub_sub_cancel, mul_one, Real.sqrt_one, one_pow, div_one] using hh
end DifferentialGeometry.PDE.RicciFlow.Soliton
