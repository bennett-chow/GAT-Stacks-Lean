import RicciFlow.CheegerNaber2015.ConeExclusion.Conclusion.AlignedCover
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Distance.Dichotomy
import RicciFlow.CheegerNaber2015.RegularConvergence.Inverse

/-! The original codimension-three limit and its angular link from compact inverse stability. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open HarmonicRadius Metric.SplitCone Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)]
  [∀ i, T2Space (M i)] [∀ i, T2Space (TangentBundle (𝓡 n) (M i))]
  [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
  (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i)) {Z : Type} [MetricSpace Z] [CompactSpace Z]
local notation "U" => positiveRegion (n - 3) Z
local notation "L" => fillingAnnulus (n - 3) Z

/-- Cheeger–Naber Theorem 5.12. The original compact metric link is isometric to the
unit two-sphere with angular distance, and the originally marked limit is Euclidean. -/
theorem round_link_and_euclidean_cone_of_codimension_three_split_limit (hn : 3 ≤ n)
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 < v) (b : SplitCone (n - 3) Z) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) → TendstoPointedGromovHausdorff M p b →
      Nonempty (Z ≃ᵢ AngularSphere (Euc 3)) ∧ ∃ e : SplitCone (n - 3) Z ≃ᵢ Euc n, e b = 0 := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  let := connectedSpace_link_of_ricci_norm_decay hn M g hg p hδ hRic hv b hvol hlim
  obtain ⟨S⟩ := nonempty_smoothSurfaceLink_of_ricci_norm_decay hn M g hg p hδ hRic hv b hvol hlim
  let := S.regionAtlas
  let := S.regionManifold
  have hk : IsCompact L := isCompact_fillingAnnulus
  let K : Set (SplitCone (n - 3) Z) := Subtype.val '' L
  have hK : IsCompact K := hk.image continuous_subtype_val
  have hKU : K ⊆ U := fun _ ⟨y, _, hy⟩ => hy ▸ y.property
  obtain ⟨τ, hτ, ⟨C⟩⟩ := hlim.exists_expandingPointedComparisons
  obtain ⟨J, σ, R, hσ, H⟩ := exists_regularChartCover_off_axis_of_ricci_norm_decay
    (fun i => M (τ i)) (fun i => g (τ i)) (fun i => hg (τ i)) (fun i => p (τ i))
    (hδ.comp hτ.tendsto_atTop) (hτ.tendsto_atTop.eventually hRic) hv b hn S hK hKU
    (hτ.tendsto_atTop.eventually hvol) C
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  let : LocallyCompactSpace U := (positiveRegion (n - 3) Z).isOpen.locallyCompactSpace
  have hRP := not_projectivePlane_of_regularChartCover_inverse (by omega : n = n - 3 + 3)
    (fun i => g (τ (σ i))) (fun i => hg (τ (σ i))) (fun i => p (τ (σ i))) b S (C.reindex σ hσ) R H
    (R.exists_eventually_aligned_inverse (fun i => hg (τ (σ i))) hk nonempty_fillingAnnulus
      (fun y hy => mem_iUnion.mpr (H.cover (mem_image_of_mem _ hy))) (by norm_num))
  let := S.linkAtlas
  let := S.linkManifold
  have hgeo := exists_geodesic_of_complete_riemannian_pointed_limit M g hg p b hlim
  have hsurf := S.ricci_eq_metric (by omega)
  obtain ⟨f, hf⟩ := Geometry.exists_round_surface_isometry_of_not_projective S.linkMetric
    (by simp) hsurf hRP
  have hcompat := S.edist_eq_intrinsic_of_round (by omega) hgeo f hf
  obtain ⟨z⟩ := Geometry.nonempty_angularSphere_isometry_of_ricci_eq_metric S.linkMetric
    (by simp) hsurf hcompat hRP
  let e := SplitCone.isometryEquivEuclideanOfRound (n - 3) 3 z
  let T : Euc (n - 3 + 3) ≃ᵢ Euc n := by
    rw [show n - 3 + 3 = n by omega]
    exact IsometryEquiv.refl _
  let J := e.trans T
  exact ⟨⟨z⟩, J.trans (IsometryEquiv.addRight (-(J b))), by simp⟩

end DifferentialGeometry
