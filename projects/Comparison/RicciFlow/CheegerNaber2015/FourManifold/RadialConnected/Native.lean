/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.RadialConnected.Link
import RicciFlow.CheegerNaber2015.FourManifold.RadialRegion.Native

/-! Connectedness of the unit link from the original fixed-window hypotheses. -/
noncomputable section
open Set Manifold MeasureTheory Metric Filter TopologicalSpace
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Integral.Measure Tensor0SBundle
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
variable {M : ℕ → Type} [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V₄ (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]
private local instance (i : ℕ) : MeasurableSpace (M i) := borel _
private local instance (i : ℕ) : BorelSpace (M i) := ⟨rfl⟩

/-- The true unit link in the fixed-window pointed limit is nonempty and connected.
The argument uses a smaller original connected quotient collar and radial projection in
the given punctured limit. The conclusion holds for its actual metric subspace topology. -/
theorem connected_radialUnitLink_of_fixed_window
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) {δ : ℕ → ℝ} (hδ : ∀ i, 0 ≤ δ i) (hδ₀ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 * δ i)
    {v : ℝ} (hv : 0 < v) (hvol : ∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) _ (g i)
      (riemannianBallOf (g i) (p i) 1))
    (hpin : Tendsto (fun i => logVolumeRatio (g i) (δ i) (p i) 4 -
      logVolumeRatio (g i) (δ i) (p i) (1 / 4)) atTop (𝓝 0)) {Y : Type*} [MetricSpace Y]
    [ProperSpace Y] (b : Y) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    TendstoPointedGromovHausdorff M p b → ConnectedSpace (radialUnitLink b) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  intro hGH
  obtain ⟨S⟩ := nonempty_smoothRadialRegion_of_fixed_window g hg p hδ hδ₀ hRic hv hvol hpin b hGH
  have hR : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ 3 := by
    filter_upwards [hδ₀.eventually_lt_const zero_lt_one] with i hi z
    linarith [hRic i z]
  obtain ⟨l,hl,r,hr,⟨y,hy⟩,H⟩ := exists_sphere_with_constant_annular_colors g hg p hR hv hvol b hGH
  let a := l/16
  have ha : 0 < a := by dsimp [a]; positivity
  have ha₁ : a < 1 := by dsimp [a]; linarith [hr.1,hr.2]
  obtain ⟨P,_,_,_⟩ := S.exists_unitLink_retraction ha ha₁ (by norm_num : (1:ℝ) < 2) (by norm_num)
  let x : radialShell b a 2 := ⟨⟨y,⟨by linarith [hy.1],by linarith [hy.2]⟩⟩,
    ⟨by change a < dist y b; dsimp [a]; linarith [hy.1],
     by change dist y b < 2; linarith [hy.2]⟩⟩
  exact { toPreconnectedSpace := S.preconnected_link_of_sphere hl hr H, toNonempty := ⟨P x⟩ }

end DifferentialGeometry.FourManifold
