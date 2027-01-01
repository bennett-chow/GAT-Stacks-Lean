/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.RicciFlow.CompactFlowBlowup
import CheegerColdingNaber.Geometry.Convergence.Curvature

/-!
# Actual smooth ancient blowups and scalar noncollapse

The data specify the original finite-time solution, times tending to its finite
endpoint, scales equal to actual basepoint curvatures and tending to infinity,
an actual complete connected ancient limiting flow, and one family of pointed
partial diffeomorphisms. Its nested open sources eventually contain every
compact set. Canonical metric derivatives converge uniformly on each compact
space-time cylinder. The eventual validity of the rescaled source times,
nonflatness, and scalar noncollapse are proved from these data.

For CFSZ, use a fixed closed oriented four-manifold as the original manifold.
The definition is dimension-general; orientation is extra ambient data, not
needed for the analytic inheritance theorem. No bounded-curvature hypothesis
is included. Sources: CFSZ arXiv:1903.09181v2, Section 1.1; Chow et al.,
*The Ricci Flow: Techniques and Applications, Part IV*,
`MSM206/tex/chapters/chapter28.tex`, definition `notes_and_commentary:lbl267`
and theorem `notes_and_commentary:lbl277`.
-/
noncomputable section
open Set Filter MeasureTheory
open scoped _root_.Manifold ContDiff _root_.Topology
namespace DifferentialGeometry.CheegerGromovCompactness
open Geometry.Curvature Integral.Measure Tensor0SBundle PDE.RicciFlow
universe u uE uH
variable {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  {H : Type uH} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
attribute [local instance] PointedRiemannianManifold.topology
  PointedRiemannianManifold.charted PointedRiemannianManifold.smooth
  PointedRiemannianManifold.t2 PointedRiemannianManifold.sigmaCompact
  PointedRiemannianManifold.t2TangentBundle

/-- Changing metrics preserves the prescribed smooth maps, basepoints and exhaustion. -/
def PointedRiemannianConvergenceMaps.withMetrics
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {φ : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X P φ)
    (g : ∀ i, SmoothRiemannianMetric I (X.obj i).M) (h : SmoothRiemannianMetric I P.M) :
    PointedRiemannianConvergenceMaps ⟨fun i => { X.obj i with metric := g i }⟩
      { P with metric := h } φ where
  partialDiffeomorph := F.partialDiffeomorph
  source_exhausts := F.source_exhausts
  base_mem := F.base_mem
  basepoint_map := F.basepoint_map

omit [FiniteDimensional ℝ E] [CompleteSpace E] [NeZero (Module.finrank ℝ E)]
  [I.Boundaryless] in
/-- Metric changes preserve the actual target domain of each prescribed map. -/
@[simp] theorem PointedRiemannianConvergenceMaps.withMetrics_target
    {X : PointedRiemannianSeq.{u, uE, uH} I} {P : PointedRiemannianManifold.{u, uE, uH} I}
    {φ : ℕ → ℕ} (F : PointedRiemannianConvergenceMaps X P φ)
    (g : ∀ i, SmoothRiemannianMetric I (X.obj i).M) (h : SmoothRiemannianMetric I P.M)
    (i : ℕ) : (F.withMetrics g h).target i = F.target i := rfl

variable {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [T2Space (TangentBundle I M)] [SigmaCompactSpace M]
  {Tmax : ℝ} (hTmax : 0 < Tmax)
  (S : SolutionOn (I := I) (M := M) (RealTimeInterval.closedOpen 0 Tmax hTmax))

/-- A finite-time flow rescaled at times, centers and positive factors, at one
backward time. The metric formula remains defined outside the original time domain. -/
def rescaledFlowSlice
    (t : ℕ → RealTimeInterval.FlowTime (RealTimeInterval.closedOpen 0 Tmax hTmax))
    (p : ℕ → M) (c : ℕ → ℝ) (hc : ∀ i, 0 < c i) (s : ℝ) : PointedRiemannianSeq I :=
  ⟨fun i => {
    M := M
    metric := scaleMetric (c i) (hc i) (S.base.metric ((t i : ℝ) + s / c i))
    basepoint := p i }⟩

/-- A complete ancient smooth blowup of an actual finite-time flow. The single
family of spatial maps works uniformly on every compact backward time interval.
There is no curvature bound, volume bound or nonflatness conclusion in the fields. -/
structure SmoothAncientBlowup where
  source_isSolution : IsSolutionOn S
  times : ℕ → RealTimeInterval.FlowTime (RealTimeInterval.closedOpen 0 Tmax hTmax)
  centers : ℕ → M
  scales : ℕ → ℝ
  scale_pos : ∀ i, 0 < scales i
  scales_tendsto : Tendsto scales atTop atTop
  times_tendsto : Tendsto (fun i => (times i : ℝ)) atTop (𝓝 Tmax)
  normalized : ∀ i, scales i = Real.sqrt (normSq0S (S.base.metric (times i))
    (centers i) 4 (metricRm04At (S.base.metric (times i)) (centers i)))
  limit : PointedRiemannianManifold.{u, uE, uH} I
  connected : ConnectedSpace limit.M
  flow : SolutionOn (I := I) (M := limit.M) (RealTimeInterval.infiniteClosed 0 0 le_rfl)
  isSolution : IsSolutionOn flow
  metric_zero : flow.base.metric 0 = limit.metric
  complete : ∀ s : ℝ, s ≤ 0 → RiemannianMetricComplete (flow.base.metric s)
  maps : PointedRiemannianConvergenceMaps
    (rescaledFlowSlice hTmax S times centers scales scale_pos 0) limit id
  converges : ∀ K : Set limit.M, IsCompact K → ∀ m : ℕ, ∀ T : ℝ, 0 < T →
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ i ≥ N, ∀ s ∈ Icc (-T) 0,
      K ⊆ maps.source i ∧
      (CanonicalMetricCompactness.canonicalSourceData
        (maps.withMetrics (fun j => scaleMetric (scales j) (scale_pos j)
          (S.base.metric ((times j : ℝ) + s / scales j))) (flow.base.metric s))
        i).derivNormSupOn K m < ε

namespace SmoothAncientBlowup
variable {hTmax S} (B : SmoothAncientBlowup hTmax S)

/-- Time slices use exactly the original spatial maps. -/
def sliceMaps (s : ℝ) : PointedRiemannianConvergenceMaps
    (rescaledFlowSlice hTmax S B.times B.centers B.scales B.scale_pos s)
    { B.limit with metric := B.flow.base.metric s } id :=
  B.maps.withMetrics (fun j => scaleMetric (B.scales j) (B.scale_pos j)
    (S.base.metric ((B.times j : ℝ) + s / B.scales j))) (B.flow.base.metric s)

/-- Uniform compact space-time convergence yields the canonical convergence data
at each actual ancient time, without changing the maps. -/
def sliceConvergence (s : ℝ) (hs : s ≤ 0) : MetricConvergenceData (B.sliceMaps s) where
  domain := CanonicalMetricCompactness.canonicalSourceData (B.sliceMaps s)
  converges := by
    intro K hK m ε hε
    obtain ⟨N, hN⟩ := B.converges K hK m (1 - s) (by linarith) ε hε
    exact ⟨N, fun i hi => hN i hi s ⟨by linarith, hs⟩⟩

omit [NeZero (Module.finrank ℝ E)] [I.Boundaryless] in
/-- Every compact ancient time interval lies in the original rescaled flow domain
for all sufficiently large indices. -/
theorem eventually_shifted_times_mem (T : ℝ) :
    ∀ᶠ i in atTop, ∀ s ∈ Icc (-T) 0,
      (B.times i : ℝ) + s / B.scales i ∈ Ico 0 Tmax := by
  have ht : ∀ᶠ i in atTop, Tmax / 2 < (B.times i : ℝ) :=
    B.times_tendsto.eventually (eventually_gt_nhds (half_lt_self hTmax))
  have hc : ∀ᶠ i in atTop, 2 * T / Tmax < B.scales i :=
    B.scales_tendsto.eventually (eventually_gt_atTop _)
  filter_upwards [ht, hc] with i hi hci s hs
  have hsmall : T / B.scales i < Tmax / 2 := by
    apply (div_lt_iff₀ (B.scale_pos i)).mpr
    have hh := (div_lt_iff₀ hTmax).mp hci
    nlinarith
  have hlow := (div_le_div_iff_of_pos_right (B.scale_pos i)).mpr hs.1
  have hhigh := div_nonpos_of_nonpos_of_nonneg hs.2 (B.scale_pos i).le
  constructor
  · rw [neg_div] at hlow
    linarith
  · exact (add_le_of_nonpos_right hhigh).trans_lt (B.times i).2.2

omit [NeZero (Module.finrank ℝ E)] in
/-- Normalization by the actual source curvature forces unit curvature in the
terminal limit and hence a nonzero curvature tensor. -/
theorem curvature_normalized_nonflat :
    Real.sqrt (normSq0S B.limit.metric B.limit.basepoint 4
      (metricRm04At B.limit.metric B.limit.basepoint)) = 1 ∧
      metricRm04At B.limit.metric B.limit.basepoint ≠ 0 := by
  let F := B.sliceMaps 0
  let C := B.sliceConvergence 0 le_rfl
  have ht := F.tendsto_curvatureNorm C (fun _ => rfl) B.limit.basepoint
  have heq (i : ℕ) : Real.sqrt (normSq0S
      ((rescaledFlowSlice hTmax S B.times B.centers B.scales B.scale_pos 0).obj i).metric
      (F.map i B.limit.basepoint) 4
      (metricRm04At
        ((rescaledFlowSlice hTmax S B.times B.centers B.scales B.scale_pos 0).obj i).metric
        (F.map i B.limit.basepoint))) = 1 := by
    have hb := F.basepoint_map i
    change F.map i B.limit.basepoint = B.centers i at hb
    rw [hb]
    change Real.sqrt (normSq0S
      (scaleMetric (B.scales i) (B.scale_pos i)
        (S.base.metric ((B.times i : ℝ) + 0 / B.scales i))) (B.centers i) 4
      (metricRm04 (scaleMetric (B.scales i) (B.scale_pos i)
        (S.base.metric ((B.times i : ℝ) + 0 / B.scales i))) (B.centers i))) = 1
    rw [zero_div, add_zero, metricRm_norm_scale, metricRm04_apply,
      ← B.normalized i, inv_mul_cancel₀ (B.scale_pos i).ne']
  change Tendsto (fun i => Real.sqrt (normSq0S
    ((rescaledFlowSlice hTmax S B.times B.centers B.scales B.scale_pos 0).obj i).metric
    (F.map i B.limit.basepoint) 4
    (metricRm04At
      ((rescaledFlowSlice hTmax S B.times B.centers B.scales B.scale_pos 0).obj i).metric
      (F.map i B.limit.basepoint)))) atTop
    (𝓝 (Real.sqrt (normSq0S (B.flow.base.metric 0) B.limit.basepoint 4
      (metricRm04At (B.flow.base.metric 0) B.limit.basepoint)))) at ht
  simp only [heq, B.metric_zero] at ht
  have hone := tendsto_nhds_unique ht tendsto_const_nhds
  refine ⟨hone, ?_⟩
  intro hz
  rw [(normSq0S_eq_zero_iff B.limit.metric B.limit.basepoint 4 _).mpr hz,
    Real.sqrt_zero] at hone
  norm_num at hone

omit [NeZero (Module.finrank ℝ E)] in
/-- One positive constant works at all times, centers and scales of an actual
complete ancient blowup of a closed four-dimensional Ricci flow. -/
theorem scalar_noncollapse [T3Space M] [CompactSpace M] [ConnectedSpace M]
    (hdim : Module.finrank ℝ E = 4) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ s : ℝ, s ≤ 0 → ∀ p : B.limit.M, ∀ r : ℝ, 0 < r →
      (∀ z ∈ riemannianBallOf (B.flow.base.metric s) p r,
        metricScalarAt (B.flow.base.metric s) z ≤ (r ^ 2)⁻¹) →
      ENNReal.ofReal (κ * r ^ 4) ≤ riemannianVolumeMeasure I B.limit.M
        (B.flow.base.metric s) (riemannianBallOf (B.flow.base.metric s) p r) := by
  let : NeZero (Module.finrank ℝ E) := ⟨by omega⟩
  obtain ⟨κ, hκ, hbelow⟩ := Perelman.strongScalarNoLocalCollapsing_four
    hTmax S B.source_isSolution hdim (ρ := 1) zero_lt_one
  refine ⟨κ, hκ, fun s hs p r hr hscalar => ?_⟩
  let τ : ℕ → RealTimeInterval.FlowTime (RealTimeInterval.closedOpen 0 Tmax hTmax) :=
    fun i => if ht : (B.times i : ℝ) + s / B.scales i ∈ Ico 0 Tmax then
      ⟨(B.times i : ℝ) + s / B.scales i, ht⟩ else ⟨0, ⟨le_rfl, hTmax⟩⟩
  have hvalid := B.eventually_shifted_times_mem (1 - s)
  have hnc : ∀ R : ℝ, 0 < R → ∀ᶠ i in atTop, ∀ q : M,
      (∀ z ∈ riemannianBallOf
        (scaleMetric (B.scales i) (B.scale_pos i)
          (S.base.metric ((B.times i : ℝ) + s / B.scales i))) q R,
        metricScalarAt (scaleMetric (B.scales i) (B.scale_pos i)
          (S.base.metric ((B.times i : ℝ) + s / B.scales i))) z ≤ (R ^ 2)⁻¹) →
      ENNReal.ofReal (κ * R ^ Module.finrank ℝ E) ≤
        riemannianVolumeMeasure I M (scaleMetric (B.scales i) (B.scale_pos i)
          (S.base.metric ((B.times i : ℝ) + s / B.scales i)))
          (riemannianBallOf (scaleMetric (B.scales i) (B.scale_pos i)
            (S.base.metric ((B.times i : ℝ) + s / B.scales i))) q R) := by
    intro R hR
    have hb := hbelow.eventually_rescaled_scalar_noncollapse hκ τ B.scales
      B.scale_pos B.scales_tendsto hR
    filter_upwards [hvalid, hb] with i hi hbi
    have heq : (τ i : ℝ) = (B.times i : ℝ) + s / B.scales i := by
      simp only [τ, dite_eq_left (hi s ⟨by linarith, hs⟩)]
    simpa only [heq] using hbi
  have hv := (B.sliceMaps s).scalar_noncollapse_of_eventually_scalar_noncollapse
    (B.sliceConvergence s hs) (fun _ => rfl) (B.complete s hs).complete κ hnc p hr hscalar
  simpa only [hdim] using hv

end SmoothAncientBlowup
end DifferentialGeometry.CheegerGromovCompactness
