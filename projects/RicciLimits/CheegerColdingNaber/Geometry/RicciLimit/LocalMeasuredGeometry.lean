/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
Authors: CheegerColdingNaber contributors
-/
import CheegerColdingNaber.Geometry.Comparison.LocalAsymptoticRicciLimit
import CheegerColdingNaber.Geometry.Comparison.RicciMeasuredSupport
import CheegerColdingNaber.Geometry.Comparison.RicciBallInterior
import CheegerColdingNaber.Geometry.Comparison.RicciBallLimitDoubling
import CheegerColdingNaber.MeasureTheory.CompactMeasureTransport

/-! Geometry of the same actual pointed measured ball limit under local Ricci bounds. -/

noncomputable section
open Bundle Manifold Set MeasureTheory
open scoped Manifold ContDiff ENNReal ProbabilityTheory NNReal
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open DifferentialGeometry BonnetMyers _root_.Metric Filter _root_.Topology Integral.Measure
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]

theorem local_measured_riemannianBall_geometry
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) (3 * R))
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (ν : ProbabilityMeasure Z) (hνL : (ν : Measure Z) (L : Set Z) = 1) (p : Z) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => (riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i))
      atTop (𝓝 ν) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (ν : Measure Z).support = (L : Set Z) ∧
    (ν : Measure Z) (ball p R) = 1 ∧
    IsUnifLocDoublingMeasure ((ν : Measure Z).comap (Subtype.val : L → Z)) ∧
    ∀ z ∈ L, ∀ r s : ℝ, 0 < r → r ≤ s → dist z p + s < R →
      (ν : Measure Z) (closedBall z s) ≤ ENNReal.ofReal ((s / r) ^ Module.finrank ℝ E) *
        (ν : Measure Z) (closedBall z r) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hν hp
  have hinner (q : ℝ) (hq : 0 < q) : ∀ᶠ i in atTop,
      ricciBoundedBelowOn (g i) (riemannianBallOf (g i) (o i) R)
        (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))) := by
    filter_upwards [hRic q hq] with i hi
    apply ricciBoundedBelowOn_mono ?_ hi
    intro x hx
    exact hx.trans_le (ENNReal.ofReal_le_ofReal (by linarith : R ≤ 3 * R))
  refine ⟨support_eq_of_riemannianBall_realization_of_eventually_local_ricci
    M g hg o (q := 1) (by norm_num) hR (hRic 1 (by norm_num)) e he L ν hL hν,
    measure_openBall_riemannian_measured_limit_eq_one_of_eventually_local_ricci
      M g hg o (q := 1) (by norm_num) hR (hinner 1 (by norm_num)) e he ν p hν hp,
    isUnifLocDoublingMeasure_of_local_riemannianBall_limit
      M g hg o (q := 1) (by norm_num) hR (hRic 1 (by norm_num)) e he L hL ν hνL hν, ?_⟩
  intro z hz r s hr hrs hmargin
  exact measured_riemannian_limit_euclidean_ratio_at_limit_point
    M g hg o hR hinner e he L hL ν p z hz hr hrs hmargin hν hp

end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
