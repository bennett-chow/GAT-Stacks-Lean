/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.Classification
import RicciFlow.CheegerNaber2015.RegularConvergence.FiniteCover.Compact

/-! Finite buffered smooth chart covers on the actual positive part of a codimension-four cone. -/
noncomputable section
open Manifold Metric Set Filter MeasureTheory WithLp
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open HarmonicRadius Metric.SplitCone Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
variable {n : ℕ} (M : ℕ → Type) [∀ i, TopologicalSpace (M i)]
  [∀ i, ChartedSpace (Euc n) (M i)] [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
  {Z : Type} [MetricSpace Z] [CompactSpace Z]

/-- This uses the prescribed expanding comparison maps and the smooth metric of the
actual off-axis locus. The source chart disks exhaust a fixed neighborhood of the compact set. -/
theorem exists_regularChartCover_off_codimensionFour_axis (hn : 4 ≤ n)
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 < v) (b : SplitCone (n - 4) Z) (S : SmoothAngularLink n (n - 4) 3 Z)
    {K : Set (SplitCone (n - 4) Z)} (hK : IsCompact K) (hKU : K ⊆ positiveRegion (n - 4) Z) :
    letI := S.regionAtlas
    letI := S.regionManifold
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) → ∀ C : ExpandingPointedComparisons p b,
      ∃ (T : Finset K) (σ : ℕ → ℕ) (R : RegularChartFamily T
        (positiveRegion (n - 4) Z) (fun i => M (σ i)) (fun i => g (σ i))), StrictMono σ ∧
        IsRegularChartCover S.regionMetric R (fun i => p (σ i)) (fun i => C.map (σ i)) K := by
  let := S.regionAtlas
  let := S.regionManifold
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 n) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol C
  let := connectedSpace_threeLink_of_ricci_norm_decay hn M g hg p hδ hRic hv b hvol C.toPointed
  let : ConnectedSpace positiveRadius := isConnected_iff_connectedSpace.mp isConnected_Ioi
  let : ConnectedSpace (positiveRegion (n - 4) Z) :=
    polarHomeomorph.connectedSpace_iff.mp inferInstance
  let : LocallyCompactSpace (positiveRegion (n - 4) Z) :=
    (positiveRegion (n - 4) Z).isOpen.locallyCompactSpace
  have ht : ∀ y ∈ K, IsTangentCone y (0 : Euc n) := by
    intro y hy
    have hp : 0 < y.snd.radius := (mem_positiveRegion_iff _).mp (hKU hy)
    cases he : y.snd with
    | vertex => simp [he, EuclideanCone.radius] at hp
    | ray r z =>
      have hh := exists_ricciFlat_modelChart_off_codimensionFour_axis hn M g hg p hδ hRic hv b
        hvol C.toPointed y.fst r z
      have hy' : toLp 2 (y.fst, EuclideanCone.ray r z) = y := by
        apply WithLp.ofLp_injective
        exact Prod.ext rfl he.symm
      exact hy' ▸ hh.1
  exact exists_regularChartCover_of_euclidean_tangents (by omega) S.regionMetric
    S.localDistance g hg p hδ hRic b hK hKU ht C

end DifferentialGeometry
