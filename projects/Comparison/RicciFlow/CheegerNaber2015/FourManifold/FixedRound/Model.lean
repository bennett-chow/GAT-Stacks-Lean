import RicciFlow.CheegerNaber2015.FourManifold.RadialLink.Classification
import RicciFlow.CheegerNaber2015.FourManifold.RadialConnected.Native

/-! The single round quotient selected from the true unit sphere in a fixed-window limit. -/
noncomputable section
open Set Manifold Metric MeasureTheory Filter
open scoped Manifold ContDiff Topology ENNReal
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Curvature Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison Integral.Measure Tensor0SBundle HarmonicRadius
local notation:max "V" n:arg => EuclideanSpace ℝ (Fin n)
private local instance : Fact (Module.finrank ℝ (V 4) = 3 + 1) := ⟨by simp⟩

universe u

/-- The actual smooth marked region and the one quotient isometric to its entire true unit
level. This same quotient will serve at every radius in the full punctured four-ball. -/
structure RoundRadialModel {Y : Type u} [MetricSpace Y] (b : Y) where
  region : SmoothRadialRegion b
  quotient : RoundSphereQuotient.{0,u} (V 4) 3
  angular : letI := region.linkAtlas; radialUnitLink b ≃ₘ⟮𝓡 3, 𝓡 3⟯ quotient.Q
  angularMetric : letI := region.linkAtlas; letI := region.linkManifold
    Diffeomorph.pullbackMetricCross quotient.gQuot angular = region.linkMetric

variable {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (V 4) (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel _
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- The original fixed radii, unit noncollapse and vanishing Ricci bound select a genuine
single spherical space form from the marked unit sphere of each pointed limit. -/
theorem nonempty_roundRadialModel_of_fixed_window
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
    TendstoPointedGromovHausdorff M p b → Nonempty (RoundRadialModel b) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hGH
  let := connected_radialUnitLink_of_fixed_window g hg p hδ hδ₀ hRic hv hvol hpin b hGH
  obtain ⟨S⟩ := nonempty_smoothRadialRegion_of_fixed_window g hg p hδ hδ₀ hRic hv hvol hpin b hGH
  obtain ⟨Q,e,he⟩ := S.exists_round_unitLink
  exact ⟨⟨S,Q,e,he⟩⟩

end DifferentialGeometry.FourManifold
