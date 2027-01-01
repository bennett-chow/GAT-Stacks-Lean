import RicciFlow.CheegerNaber2015.FourManifold.RadialAtlas.Model
import RicciFlow.CheegerNaber2015.FourManifold.FixedWindow.AnnularCharts

/-! The marked radial model exists at every interior point of the punctured limit four-ball. -/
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

/-- All points of the ambient punctured four-ball have a smooth radial coefficient model
under a common prescribed comparison, with no prior regularity of that limit space. -/
theorem nonempty_markedRadialModel_of_fixed_window_comparisons
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 * δ i)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
      (riemannianBallOf (g i) (p i) 1))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (b : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    ∀ _C : ExpandingPointedComparisons p b, ∀ y : Y, 0 < dist y b → dist y b < 4 →
      Nonempty (MarkedRadialModel b y) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro C y hpos hlt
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
  obtain ⟨τ,hτ,hall⟩ := extraction_forall_of_eventually (fun _ : ℕ => hgood)
  choose φ hφ using fun i => (hall i).2
  let r' := min 1 r
  have horig i : (riemannianEDistOf (g (τ i)) (p (τ i)) (o (τ i))).toReal ≤ B := by
    change dist (p (τ i)) (o (τ i)) ≤ B
    rw [dist_comm]
    exact (hall i).1
  exact nonempty_markedRadialModel_of_charts (fun i => g (τ i)) (fun i => hg (τ i))
    (fun i => p (τ i)) (fun i => hδ (τ i)) (hδ₀.comp hτ.tendsto_atTop) (fun i => hRic (τ i))
    (hpin.comp hτ.tendsto_atTop) (r := r') (min_le_left ..)
    (fun i => (hφ i).mono (lt_min zero_lt_one hr) (min_le_right ..)) hB horig b y
    (C.reindex τ hτ) (hy.comp hτ.tendsto_atTop)

/-- The intrinsic smooth regularity, radial Hessian and curvature conclusions hold throughout
the genuine punctured open four-ball of every proper pointed limit in the fixed-window sequence. -/
theorem nonempty_markedRadialModel_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 * δ i)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
      (riemannianBallOf (g i) (p i) 1))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0))
    {Y : Type*} [MetricSpace Y] [ProperSpace Y] (b : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p b → ∀ y : Y, 0 < dist y b → dist y b < 4 →
      Nonempty (MarkedRadialModel b y) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hGH
  obtain ⟨σ,hσ,⟨C⟩⟩ := hGH.exists_expandingPointedComparisons
  exact nonempty_markedRadialModel_of_fixed_window_comparisons (fun i => g (σ i))
    (fun i => hg (σ i)) (fun i => p (σ i)) (fun i => hδ (σ i)) (hδ₀.comp hσ.tendsto_atTop)
    (fun i => hRic (σ i)) hv (fun i => hvol (σ i)) (hpin.comp hσ.tendsto_atTop) b C

end DifferentialGeometry.FourManifold
