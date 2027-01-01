/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.ScalarNoncollapseFour
import CheegerColdingNaber.Geometry.Curvature.ScalarNoncollapseScaling
import CheegerColdingNaber.Geometry.Convergence.ScalarNoncollapseLimit

/-!
# Scalar noncollapse of closed four-flow blowups

A single positive constant depends on the original closed four-dimensional
Ricci flow. It works for every diverging positive rescaling, every sequence of
source times and centers, every subsequence, and every complete canonical smooth
pointed limit. Scalar flatness of the limit is not needed. This is the spatial
inheritance step in the original CFSZ singularity-model noncollapse theorem.

Source: Chow et al., *The Ricci Flow: Techniques and Applications, Part IV*,
`MSM206/tex/chapters/chapter28.tex`, theorems `notes_and_commentary:lbl266`
and `notes_and_commentary:lbl277` and the intervening rescaling argument.
-/

namespace DifferentialGeometry.PDE.RicciFlow.Perelman
open Set Filter MeasureTheory Geometry.Curvature
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open scoped _root_.Manifold ContDiff _root_.Topology
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A bounded physical noncollapse scale becomes every fixed rescaled scale
along positive factors tending to infinity. The constant and actual centers survive. -/
theorem StronglyScalarKappaNoncollapsedBelowScale.eventually_rescaled_scalar_noncollapse
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D} {κ ρ : ℝ}
    (hκ : 0 < κ) (hbelow : StronglyScalarKappaNoncollapsedBelowScale S κ ρ)
    (t : ℕ → RealTimeInterval.FlowTime D) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i)
    (hlim : Tendsto c atTop atTop) {R : ℝ} (hR : 0 < R) :
    ∀ᶠ i in atTop, ∀ p : M,
      (∀ z ∈ riemannianBallOf (scaleMetric (c i) (hc i) (S.base.metric (t i))) p R,
        metricScalarAt (scaleMetric (c i) (hc i) (S.base.metric (t i))) z ≤ (R ^ 2)⁻¹) →
      ENNReal.ofReal (κ * R ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I M (scaleMetric (c i) (hc i) (S.base.metric (t i)))
          (riemannianBallOf (scaleMetric (c i) (hc i) (S.base.metric (t i))) p R) := by
  have hscale : ∀ᶠ i in atTop, R ≤ Real.sqrt (c i) * ρ :=
    ((Real.tendsto_sqrt_atTop.comp hlim).atTop_mul_const hbelow.1).eventually
      (eventually_ge_atTop R)
  filter_upwards [hscale] with i hi p hp
  apply scalar_noncollapse_scaleMetric_below_scale (S.base.metric (t i)) κ ρ ?_
    (c i) (hc i) p hR ((div_le_iff₀ (Real.sqrt_pos.mpr (hc i))).mpr (by
      simpa only [mul_comm] using hi)) hp
  intro q r hr hrρ hscalar
  let B : FlowMetricBall S (t i) := ⟨q, r, hr⟩
  have hB : B.IsScalarControlled := by
    intro z hz
    have hh := mul_le_mul_of_nonneg_left (hscalar z hz) (sq_nonneg r)
    rw [mul_inv_cancel₀ (sq_pos_of_pos hr).ne'] at hh
    exact hh
  have hb := (hbelow.2 (t i) B hrρ hB B rfl le_rfl).2
  simpa only [FlowMetricBall.volume, FlowMetricBall.set, FlowMetricBall.setAt,
    volumeMeasureOn_eq_metric, SolutionOn.family_metric, riemannianBallOf, B,
    ENNReal.ofReal_mul hκ.le, ENNReal.ofReal_pow hr.le] using hb

attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Every complete pointed smooth blowup limit of a fixed closed four-flow is
scalar noncollapsed at all centers and scales. No scalar flatness or curvature
bound is assumed for the limit. -/
theorem exists_scalar_noncollapse_of_compact_four_flow_blowup
    [I.Boundaryless] [T3Space M] [CompactSpace M] [ConnectedSpace M]
    [T2Space (TangentBundle I M)]
    {Tmax : ℝ} (hTmax : 0 < Tmax)
    (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 Tmax hTmax))
    (hS : IsSolutionOn S) (hdim : Module.finrank ℝ E = 4) :
    ∃ κ : ℝ, 0 < κ ∧ ∀
    (t : ℕ → RealTimeInterval.FlowTime (RealTimeInterval.closedOpen 0 Tmax hTmax))
    (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i), Tendsto c atTop atTop →
    let X : PointedRiemannianSeq I := ⟨fun i => {
      M := M, metric := scaleMetric (c i) (hc i) (S.base.metric (t i)), basepoint := p i }⟩
    ∀ {P : PointedRiemannianManifold.{u, uE, uH} I} {φ : ℕ → ℕ},
      StrictMono φ → ∀ (F : PointedRiemannianConvergenceMaps X P φ) (C : MetricConvergenceData F),
      (∀ i, C.domain i = CanonicalMetricCompactness.canonicalSourceData F i) →
      MetricComplete P → ∀ q : P.M, ∀ R : ℝ, 0 < R →
      (∀ z ∈ riemannianBallOf P.metric q R, metricScalarAt P.metric z ≤ (R ^ 2)⁻¹) →
      ENNReal.ofReal (κ * R ^ 4) ≤
        riemannianVolumeMeasure I P.M P.metric (riemannianBallOf P.metric q R) := by
  let : CompleteSpace E := FiniteDimensional.complete ℝ E
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨κ, hκ, hbelow⟩ := strongScalarNoLocalCollapsing_four hTmax S hS hdim
    (ρ := 1) zero_lt_one
  refine ⟨κ, hκ, fun t p c hc hlim {P} {φ} hφ F C hC hPc q R hR hscalar => ?_⟩
  have hn := F.scalar_noncollapse_of_eventually_scalar_noncollapse C hC hPc κ
    (fun r hr => hφ.tendsto_atTop.eventually
      (hbelow.eventually_rescaled_scalar_noncollapse hκ t c hc hlim hr)) q hR hscalar
  simpa only [hdim] using hn
end DifferentialGeometry.PDE.RicciFlow.Perelman
