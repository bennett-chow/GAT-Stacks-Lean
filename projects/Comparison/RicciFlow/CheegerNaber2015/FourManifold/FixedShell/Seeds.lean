/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.FixedShell.FiniteCover
import RicciFlow.CheegerNaber2015.FourManifold.RadialRegion.Native
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.AnnularCharts

/-! Original harmonic chart seeds on the genuine fixed-window punctured region. -/
noncomputable section
open Manifold Metric Set Filter TopologicalSpace MeasureTheory
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open HarmonicRadius Geometry.Operator Geometry.Connection Geometry.Curvature Tensor0SBundle
  Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Integral.Measure
local notation "E" => Coordinates 4
variable {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel _
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- Each point in the punctured ball supplies a positive original harmonic radius with
the center following the given GH comparison throughout the sequence. -/
theorem nonempty_movingChartSeed_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 * δ i)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
      (riemannianBallOf (g i) (p i) 1))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {Y : Type*} [MetricSpace Y] (b : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ C : ExpandingPointedComparisons p b, ∀ y : puncturedFourBall b,
      Nonempty (MovingChartSeed g p b y.val (puncturedFourBall b) C.map C.error) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C x
  let y := x.val
  have hpos : 0 < dist y b := x.property.1
  have hlt : dist y b < 4 := x.property.2
  let t := dist y b / 2
  let B := (dist y b+4)/2
  have hB : B < 4 := by dsimp [B]; linarith
  have ht : 0 < t := half_pos hpos
  obtain ⟨r,hr,H⟩ := exists_uniform_annular_chart_radius_of_fixed_window hv ht hB
  obtain ⟨o,ho,hnear,_⟩ := C.exists_recentered_lifts y
  have hy : Tendsto (fun i => C.map i (o i)) atTop (𝓝 y) := by
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    filter_upwards [hnear,C.error_zero.eventually_lt_const hε] with i h₁ h₂
    exact h₁.trans_lt h₂
  have hp : Tendsto (fun i => C.map i (p i)) atTop (𝓝 b) :=
    tendsto_const_nhds.congr fun i => (C.base i).symm
  have hdist := C.tendsto_dist_of_convergent_lifts ho (B := 0)
    (Eventually.of_forall fun _ => (dist_self _).le) hy hp
  have hch := H M g hg p δ hδ hδ₀ hRic hvol hpin
  have hgood : ∀ᶠ i in atTop, dist (o i) (p i) ≤ B ∧ HasEllipticChart (g i) (1 / 2) 2 (o i) r := by
    filter_upwards [hch,hdist.eventually_const_lt (show t < dist y b from half_lt_self hpos),
      hdist.eventually_lt_const (show dist y b < B by dsimp [B]; linarith)] with i hi h₁ h₂
    exact ⟨h₂.le,hi (o i) h₁.le h₂.le⟩
  obtain ⟨s,hs,hsU⟩ := Metric.mem_nhds_iff.mp ((puncturedFourBall b).isOpen.mem_nhds x.property)
  let t' := min (min r 1) (s/2)
  have hr' : 0 < t' := lt_min (lt_min hr zero_lt_one) (half_pos hs)
  have hr₁ : t' ≤ 1 := (min_le_left ..).trans (min_le_right ..)
  have hrU : closedBall y t' ⊆ puncturedFourBall b :=
    (closedBall_subset_ball ((min_le_right ..).trans_lt (half_lt_self hs))).trans hsU
  refine ⟨⟨t',hr',hr₁,hrU,o,ho,hnear,?_⟩⟩
  filter_upwards [hgood] with i hi
  obtain ⟨φ,hφ⟩ := hi.2
  exact ⟨φ,hφ.mono hr' ((min_le_left ..).trans (min_le_left ..))⟩

end DifferentialGeometry.FourManifold
