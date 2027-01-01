import RicciFlow.VolumeDichotomy.BackwardMovingBallRebase
import RicciFlow.VolumeDichotomy.CanonicalInnerGeometry

/-! # Adjustable backward windows in the one original closed source

The depth covers [-Bq,0], with one further old time unit used to certify
strict positivity of the physical source times. This is only a source-window
and metric-comparison producer: P*-ball inclusion and the curvature-moment
comparison inequality are not asserted here.
-/
noncomputable section
open Set Filter DifferentialGeometry DifferentialGeometry.Geometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.PDE.RicciFlow DifferentialGeometry.PDE.RicciFlow.Soliton
open scoped Manifold ContDiff Topology
namespace RicciFlow.VolumeDichotomy

/-- A witness depth with a full old time unit before the requested background. -/
def backwardMovingBallSourceDepth (B q : ℝ) : ℕ := ⌈B * q⌉₊ + 1

theorem backwardMovingBall_background_subset_classicalSlab (B q : ℝ) :
    Icc (-B * q) 0 ⊆ (classicalSlab (backwardMovingBallSourceDepth B q)).carrier := by
  have hc : B * q ≤ (⌈B * q⌉₊ : ℝ) := Nat.le_ceil _
  intro s hs
  change - ((backwardMovingBallSourceDepth B q : ℝ) + 1) ≤ s ∧ s ≤ 0
  unfold backwardMovingBallSourceDepth
  push_cast
  exact ⟨by linarith [hs.1], hs.2⟩

theorem backwardMovingBall_estimate_window_subset {B q : ℝ} (hB : 1 ≤ B) (hq : 0 ≤ q) :
    Icc (1 - q) 0 ⊆ Icc (-B * q) 0 := by
  intro s hs
  have := mul_le_mul_of_nonneg_right hB hq
  constructor <;> nlinarith [hs.1, hs.2]

theorem backwardMovingBall_nash_window_subset {B q L : ℝ}
    (hB : 2 * L ^ 2 ≤ B) (hq : 0 ≤ q) :
    Icc (-2 * L ^ 2 * q) 0 ⊆ Icc (-B * q) 0 := by
  intro s hs
  have := mul_le_mul_of_nonneg_right hB hq
  constructor <;> nlinarith [hs.1, hs.2]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [CompleteSpace E]
  {M N : Type*} [TopologicalSpace M] [TopologicalSpace N]
  [ChartedSpace E M] [ChartedSpace E N]
  [IsManifold 𝓘(ℝ, E) ∞ M] [IsManifold 𝓘(ℝ, E) ∞ N]
  [SigmaCompactSpace M] [SigmaCompactSpace N] [T2Space M] [T2Space N]
  [T2Space (TangentBundle 𝓘(ℝ, E) M)] [T2Space (TangentBundle 𝓘(ℝ, E) N)]
  [ConnectedSpace M]
  {g : SmoothRiemannianMetric 𝓘(ℝ, E) M} {f : C^∞⟮𝓘(ℝ, E), M; ℝ⟯}
  {hn : normalizedGradientRicciSoliton g f} {o : M}
namespace CandidateCanonicalLimitWitness

/-- All physical source times of the chosen background interval lie strictly
inside the existing closed flow. In particular old time zero needs no future
extension of the original comparison model. -/
theorem backwardMovingBall_source_time_regular
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    {B q : ℝ} (hB : 1 ≤ B) (hq : 0 < q) (j : ℕ)
    {s : ℝ} (hs : s ∈ Icc (-B * q) 0) :
    let n := backwardMovingBallSourceDepth B q
    let i := (W.tail n).offset + j
    W.source.time i + s / W.source.scale i ∈ Ioo 0 W.source.T := by
  intro n i
  have hc : B * q ≤ (⌈B * q⌉₊ : ℝ) := Nat.le_ceil _
  have hprod : 0 < B * q := mul_pos (lt_of_lt_of_le zero_lt_one hB) hq
  have hr : -B * q - 1 ∈ (classicalSlab n).regular := by
    change - ((backwardMovingBallSourceDepth B q : ℝ) + 1) < -B * q - 1 ∧ -B * q - 1 < 0
    unfold backwardMovingBallSourceDepth
    push_cast
    constructor <;> linarith
  have hstart := (W.tail n).regular j hr
  change 0 < W.source.time i + (-B * q - 1) / W.source.scale i ∧
    W.source.time i + (-B * q - 1) / W.source.scale i < W.source.T at hstart
  have hcarrier := (W.tail n).source_time_mem j
    (backwardMovingBall_background_subset_classicalSlab B q hs)
  have hm := div_le_div_of_nonneg_right (show - B * q - 1 ≤ s by linarith [hs.1])
    (W.source.scale_pos i).le
  exact ⟨by linarith [hstart.1], hcarrier.2⟩

/-- The old estimate interval uses the same source tail as the adjustable
background interval. -/
theorem backwardMovingBall_estimate_source_time_regular
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    {B q : ℝ} (hB : 1 ≤ B) (hq : 0 < q) (j : ℕ)
    {s : ℝ} (hs : s ∈ Icc (1 - q) 0) :
    let n := backwardMovingBallSourceDepth B q
    let i := (W.tail n).offset + j
    W.source.time i + s / W.source.scale i ∈ Ioo 0 W.source.T :=
  W.backwardMovingBall_source_time_regular hB hq j
    (backwardMovingBall_estimate_window_subset hB hq.le hs)

/-- For a comparison radius L sqrt q, choose B = max 1 (2 L²).
The full Nash/Theorem 2.28 background interval is available in the original
closed source, without assuming a P*-ball containment or an estimate. -/
theorem backwardMovingBall_nash_source_time_regular
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    {q : ℝ} (hq : 0 < q) (L : ℝ) (j : ℕ)
    {s : ℝ} (hs : s ∈ Icc (-2 * L ^ 2 * q) 0) :
    let n := backwardMovingBallSourceDepth (max 1 (2 * L ^ 2)) q
    let i := (W.tail n).offset + j
    W.source.time i + s / W.source.scale i ∈ Ioo 0 W.source.T :=
  W.backwardMovingBall_source_time_regular (le_max_left _ _) hq j
    (backwardMovingBall_nash_window_subset (le_max_right _ _) hq.le hs)

/-- Uniform all-order spatial metric convergence on the selected negative-time
background is supplied by the actual witness, with its existing common maps. -/
theorem backwardMovingBall_metric_jets
    (W : CandidateCanonicalLimitWitness (N := N) g f hn o)
    (B q : ℝ) {K : Set M} (hK : IsCompact K) (m : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    let n := backwardMovingBallSourceDepth B q
    ∃ j₀ : ℕ, ∀ j ≥ j₀, K ⊆ (W.comparisonBumps n).grow j ∧
      ∀ s ∈ Icc (-B * q) 0, metricDerivNormSupOn K m (W.metricExtension n j s)
        (canonicalMetricFamily g f 1 hn.1 hn.2.1 s) g < δ := by
  intro n
  obtain ⟨j₀, hj⟩ := W.metricExtension_converges n hK m
    (backwardMovingBall_background_subset_classicalSlab B q) hδ
  refine ⟨j₀, fun j hj' => ⟨(hj j hj').1, ?_⟩⟩
  intro s hs
  have h := (hj j hj').2 s hs
  change metricDerivNormSupOn K m (W.metricExtension n j s)
    (canonicalMetricFamily g f 1 hn.1 hn.2.1 s)
    (canonicalMetricFamily g f 1 hn.1 hn.2.1 0) < δ at h
  simpa only [canonicalMetricFamily_zero] using h

end CandidateCanonicalLimitWitness
end RicciFlow.VolumeDichotomy
