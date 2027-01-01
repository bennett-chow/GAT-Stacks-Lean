/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import RicciFlow.CheegerNaber2015.RicciLimits.Recovered.Geometry.Comparison.WeightedRicciLimit
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Comparison.ModelCurvatureLimit
import Mathlib.Analysis.SpecificLimits.Basic

/-! Asymptotically nonnegative Ricci bounds give sharp Euclidean comparison for the same
weighted actual limit measure. A separate measure lemma passes a whole family of
hyperbolic comparisons to its zero-curvature limit. Source: CC I(1.5)--(1.12). -/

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

theorem weighted_measured_riemannian_limit_euclidean_ratio
    (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace H (M i)]
    [∀ i, IsManifold I ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle I (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric I (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (o : ∀ i, M i)
    {R : ℝ} (hR : 0 < R)
    (hRic : ∀ q : ℝ, 0 < q → ∀ᶠ i in atTop, RicciBoundedBelow (g i)
      (((Module.finrank ℝ E - 1 : ℕ) : ℝ) * (-(q ^ 2))))
    {Z : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    (e : ∀ i, riemannianClosedBallOf (g i) (o i) R → Z)
    (he : ∀ i x y, edist (e i x) (e i y) =
      riemannianEDistOf (g i) (x : M i) (y : M i))
    (L : TopologicalSpace.NonemptyCompacts Z)
    (hL : Tendsto (fun i => hausdorffDist (range (e i)) (L : Set Z)) atTop (𝓝 0))
    (μ : FiniteMeasure Z) (w : ℕ → ℝ≥0) (hμ : μ ≠ 0) (p z : Z) (hz : z ∈ L)
    {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s) (hmargin : dist z p + s < R) :
    let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    Tendsto (fun i => w i •
      ((riemannianBallProbability (g i) (hg i) (o i) R hR).map (e i)).toFiniteMeasure)
      atTop (𝓝 μ) →
    Tendsto (fun i => e i ⟨o i, by
      change riemannianEDistOf (g i) (o i) (o i) ≤ ENNReal.ofReal R
      rw [riemannianEDistOf_self]; exact bot_le⟩) atTop (𝓝 p) →
    (μ : Measure Z) (closedBall z s) ≤
      ENNReal.ofReal ((s / r) ^ Module.finrank ℝ E) * (μ : Measure Z) (closedBall z r) := by
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  dsimp only
  intro hconv hp
  let q : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hq : ∀ n, 0 < q n := fun n => by dsimp [q]; positivity
  have hqzero : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hbound (n : ℕ) := weighted_measured_riemannian_limit_closedBall_ratio_of_eventually_ricci
    M g hg o (hq n).le hR (hRic (q n) (hq n)) e he L hL μ w hμ p z hz hr hrs hmargin hconv hp
  have hratio := tendsto_hyperbolicRadialVolume_ratio_zero (Module.finrank ℝ E - 1)
    hr (hr.le.trans hrs) q (Eventually.of_forall fun n => (hq n).le) hqzero
  have hn : 1 ≤ Module.finrank ℝ E := Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
  rw [Nat.sub_add_cancel hn] at hratio
  have hcoef := (ENNReal.continuous_ofReal.tendsto _).comp hratio
  have hmul := ENNReal.Tendsto.mul_const hcoef
    (Or.inr (measure_ne_top (μ : Measure Z) (closedBall z r)))
  exact ge_of_tendsto hmul (Eventually.of_forall hbound)
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
namespace DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open Set Filter _root_.Metric MeasureTheory
open scoped _root_.Topology ENNReal

/-- All positive-curvature-parameter hyperbolic comparisons imply the sharp
Euclidean comparison, for the same measure. -/
theorem closedBall_euclidean_ratio_of_hyperbolic_comparison
    {Y : Type*} [PseudoMetricSpace Y] [MeasurableSpace Y] (μ : Measure Y) (d : ℕ)
    (z : Y) {r s : ℝ} (hr : 0 < r) (hrs : r ≤ s)
    (hcomp : ∀ q : ℝ, 0 < q → μ (closedBall z s) ≤
      ENNReal.ofReal (hyperbolicRadialVolume q d s / hyperbolicRadialVolume q d r) *
        μ (closedBall z r)) :
    μ (closedBall z s) ≤ ENNReal.ofReal ((s / r) ^ (d + 1)) * μ (closedBall z r) := by
  let q : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hq : ∀ n, 0 < q n := fun n => by dsimp [q]; positivity
  have hqzero : Tendsto q atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hratio := tendsto_hyperbolicRadialVolume_ratio_zero d hr (hr.le.trans hrs) q
    (Eventually.of_forall fun n => (hq n).le) hqzero
  have hcoef := (ENNReal.continuous_ofReal.tendsto _).comp hratio
  have hpos : 0 < ENNReal.ofReal ((s / r) ^ (d + 1)) :=
    ENNReal.ofReal_pos.mpr (pow_pos (div_pos (hr.trans_le hrs) hr) _)
  exact ge_of_tendsto (ENNReal.Tendsto.mul_const hcoef (Or.inl hpos.ne'))
    (Eventually.of_forall fun n => hcomp (q n) (hq n))
end DifferentialGeometry.Geometry.Riemannian.VolumeComparison
