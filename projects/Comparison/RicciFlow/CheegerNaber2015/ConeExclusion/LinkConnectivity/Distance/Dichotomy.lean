import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Connected
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Distance.AngularMetric
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.SurfaceCurvature
import RicciFlow.CheegerNaber2015.ConeExclusion.RoundLimit

/-! The exact (5.13) dichotomy for the original limit metric. -/
noncomputable section
open Manifold Metric Filter MeasureTheory
open scoped Topology ContDiff Manifold ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- The codimension-three split limit is Euclidean if its compact angular surface is
not the real projective plane. The marked point may be arbitrary in the original limit. -/
theorem exists_based_isometry_euclidean_of_nonprojective_codimension_three_split_limit
    {n : ℕ} (hn : 3 ≤ n)
    (M : ℕ → Type u) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 < v) {Z : Type u} [MetricSpace Z] [CompactSpace Z]
    (b : SplitCone (n - 3) Z) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) → TendstoPointedGromovHausdorff M p b →
    (¬ Nonempty (Z ≃ₜ Projectivization ℝ (Euc 3))) →
    ∃ e : SplitCone (n - 3) Z ≃ᵢ Euc n, e b = 0 := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hv₁ hlim hRP
  let := connectedSpace_link_of_ricci_norm_decay hn M g hg p hδ hRic hv b hv₁ hlim
  obtain ⟨S⟩ := nonempty_smoothSurfaceLink_of_ricci_norm_decay hn M g hg p hδ hRic hv b hv₁ hlim
  let := S.linkAtlas
  let := S.linkManifold
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  have hgeo := exists_geodesic_of_complete_riemannian_pointed_limit M g hg p b hlim
  have hs := S.ricci_eq_metric (by omega)
  obtain ⟨f, hf⟩ := Geometry.exists_round_surface_isometry_of_not_projective
    S.linkMetric (by simp) hs hRP
  have hc := S.edist_eq_intrinsic_of_round (by omega) hgeo f hf
  obtain ⟨e, _⟩ := Geometry.exists_pointed_euclidean_isometry_of_surface_link (n - 3)
    S.linkMetric (by simp) hs hc hRP
  let T : Euc (n - 3 + 3) ≃ᵢ Euc n := by
    rw [show n - 3 + 3 = n by omega]
    exact IsometryEquiv.refl _
  let J := e.trans T
  exact ⟨J.trans (IsometryEquiv.addRight (-(J b))), by simp⟩

end DifferentialGeometry
