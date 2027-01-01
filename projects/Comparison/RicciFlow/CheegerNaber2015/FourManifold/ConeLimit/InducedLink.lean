/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.AngularAtlas
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.RegionMetric

/-! The intrinsic smooth angular manifold at radius one and the metric induced from the Ricci-
flat region. -/
noncomputable section
open Metric Manifold Set Filter WithLp
open scoped ContDiff Manifold Topology
namespace Metric.SplitCone
open DifferentialGeometry DifferentialGeometry.Geometry Geometry.Curvature
variable {k n d : ℕ} {Z : Type*} [MetricSpace Z]
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- The unit link, as a smooth isometrically immersed submanifold in the Ricci-flat region.
The ambient distances locally come from that same global smooth metric. -/
structure SmoothAngularLink (n k d : ℕ) (Z : Type*) [MetricSpace Z] where
  regionAtlas : ChartedSpace (Euc n) (positiveRegion k Z)
  regionCharts : letI := regionAtlas; ∀ x : positiveRegion k Z,
    ∃ C : RiemannianModelChart n (x : SplitCone k Z), chartAt (Euc n) x = (C.onOpen _ x).chart
  regionManifold : letI := regionAtlas; IsManifold (𝓡 n) ∞ (positiveRegion k Z)
  regionMetric : letI := regionAtlas; SmoothRiemannianMetric (𝓡 n) (positiveRegion k Z)
  ricciFlat : letI := regionAtlas; letI := regionManifold; ∀ p, ricciTensor regionMetric p = 0
  localDistance : letI := regionAtlas; ∀ p : positiveRegion k Z, ∃ U ∈ 𝓝 p,
    ∀ x ∈ U, ∀ y ∈ U, riemannianEDistOf regionMetric x y = edist x y
  linkAtlas : ChartedSpace (Euc d) Z
  linkManifold : letI := linkAtlas; IsManifold (𝓡 d) ∞ Z
  linkMetric : letI := linkAtlas; SmoothRiemannianMetric (𝓡 d) Z
  smoothInclusion : letI := regionAtlas; letI := linkAtlas;
    ContMDiff (𝓡 d) (𝓡 n) ∞ (unitSection (Z := Z) k)
  injectiveDifferential : letI := regionAtlas; letI := linkAtlas;
    ∀ z : Z, Function.Injective (mfderiv (𝓡 d) (𝓡 n) (unitSection k) z)
  inducedMetric : letI := regionAtlas; letI := linkAtlas; ∀ (z : Z) (v w : TangentSpace (𝓡 d) z),
    linkMetric.inner z v w = regionMetric.inner (unitSection k z)
      (mfderiv (𝓡 d) (𝓡 n) (unitSection k) z v) (mfderiv (𝓡 d) (𝓡 n) (unitSection k) z w)

/-- A local Ricci-flat model at every point off the axis supplies the full angular manifold and
its induced metric in the original topology of the angular link. -/
theorem nonempty_smoothAngularLink_of_model_charts [CompactSpace Z] (hn : n = k + d + 1)
    (A : ∀ p : positiveRegion k Z, RiemannianModelChart n (p : SplitCone k Z))
    (hR : ∀ p y, y ∈ (A p).chart.target → ricciTensor (A p).modelMetric y = 0) :
    Nonempty (SmoothAngularLink n k d Z) := by
  have : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp [hn]⟩
  let U := positiveRegion k Z
  let : LocallyCompactSpace U := U.isOpen.locallyCompactSpace
  let B := fun p => (A p).onOpen U p
  let C := riemannianModelChartedSpace B
  let := C
  let hM := riemannianModelChartedSpace_isManifold B
  let := hM
  obtain ⟨g, _, hg, hd⟩ := exists_ricciFlat_metric_with_patches B (fun p y hy => hR p y hy.1)
  obtain ⟨S, hS, hi, hinj⟩ := exists_angular_atlas_of_model_charts hn A
  let := S
  let := hS
  exact ⟨⟨C, fun x => ⟨A x, rfl⟩, hM, g, hg, hd, S, hS,
    g.pullbackOfImmersion (unitSection k) hi hinj,
    hi, hinj, g.pullbackOfImmersion_inner _ hi hinj⟩⟩

end Metric.SplitCone
