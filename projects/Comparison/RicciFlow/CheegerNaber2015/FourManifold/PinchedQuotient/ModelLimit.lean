/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.OrbitVolume.OriginalCone
import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.Catalogue
import RicciFlow.CheegerNaber2015.FourManifold.PinchedQuotient.Observation

/-! The actual four-dimensional blowup is realized by a member of a preselected finite list. -/
noncomputable section
open Set Metric Filter MeasureTheory Manifold
open scoped ENNReal Topology ContDiff Manifold
namespace DifferentialGeometry.FourManifold
open Integral.Measure DifferentialGeometry.Geometry Geometry.Riemannian
  Geometry.Riemannian.BonnetMyers
  Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle
local notation "V" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- The same catalogue works for all pointed sequences, and its chosen member realizes
all observation radii simultaneously in the limit. -/
theorem exists_catalogued_orbit_limit {v : ℝ} (hv : 0 < v) :
    ∃ models : Finset (RoundSphereQuotient.{0,0} V 3),
      (∀ D ∈ models, (Nat.card D.Γ : ℝ)*v ≤ euclideanUnitBallVolume 4) ∧
    ∀ (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace V (M i)]
    [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i))
    (_hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (_hδ : Tendsto δ atTop (𝓝 0))
    (_hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {Z : Type} [MetricSpace Z] [CompactSpace Z],
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) →
    TendstoPointedGromovHausdorff M p (SplitCone.vertex : SplitCone 0 Z) →
    ∃ D ∈ models, letI := deckFintype D
      TendstoPointedGromovHausdorff M p (orbitProjection D.ρ.range 0) := by
  obtain ⟨models,hm,hcov⟩ := exists_finite_round_links_of_group_order hv
  refine ⟨models,hm,?_⟩
  intro M _ _ _ _ _ _ _ g hg p δ hδ hRic Z _ _
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hGH
  obtain ⟨S,Q,e,he,hQ,_,_⟩ := exists_bounded_round_group_of_cone_limit M g hg p hδ hRic hv hvol hGH
  let := S.linkAtlas
  let := S.linkManifold
  obtain ⟨D,hD,f,hf⟩ := hcov Q hQ
  have hlink : Diffeomorph.pullbackMetricCross D.gQuot (e.trans f) = S.linkMetric := by
    rw [← Diffeomorph.pullbackMetricCross_trans,hf,he]
  let := deckFintype D
  obtain ⟨F,hF,_⟩ := S.exists_transverse_orbit_isometry (by decide)
    (exists_geodesic_of_complete_riemannian_pointed_limit M g hg p _ hGH) D (e.trans f) hlink
  refine ⟨D,hD,?_⟩
  rw [← hF]
  exact hGH.map_target_isometryEquiv ((SplitCone.zeroIsometry Z).trans F)

end DifferentialGeometry.FourManifold
