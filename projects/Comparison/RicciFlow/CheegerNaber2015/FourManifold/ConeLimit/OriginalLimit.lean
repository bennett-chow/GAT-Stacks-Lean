/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.ModelCharts
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.InducedLink

/-! The original limit of Theorem 8.6 has a genuine smooth angular three-manifold. -/
noncomputable section
open Manifold Metric Filter Set WithLp MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- In Theorem 8.6 the actual compact angular link is a smooth three-manifold. Its unit inclusion
is isometrically immersed in the smooth Ricci-flat regular part of the limit. -/
theorem nonempty_smooth_threeLink_of_ricci_norm_decay {n : ℕ} (hn : 4 ≤ n)
    (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace (Euc n) (M i)]
    [∀ i, IsManifold (𝓡 n) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, T2Space (TangentBundle (𝓡 n) (M i))] [∀ i, SigmaCompactSpace (M i)]
    [∀ i, ConnectedSpace (M i)] (g : ∀ i, SmoothRiemannianMetric (𝓡 n) (M i))
    (hg : ∀ i, RiemannianMetricComplete (g i)) (p : ∀ i, M i) {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ᶠ i in atTop, ∀ z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    {v : ℝ} (hv : 0 < v) {Z : Type} [MetricSpace Z] [CompactSpace Z]
    (b : SplitCone (n - 4) Z) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
      fun i => Manifold.metrizableSpace (𝓡 n) (M i)
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ᶠ i in atTop, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 n) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) → TendstoPointedGromovHausdorff M p b →
    Nonempty (SplitCone.SmoothAngularLink n (n - 4) 3 Z) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  have H := exists_ricciFlat_modelChart_off_codimensionFour_axis hn M g hg p hδ hRic hv b hvol hlim
  have HC (x : SplitCone.positiveRegion (n - 4) Z) :
      ∃ A : RiemannianModelChart n x.val,
        ∀ y ∈ A.chart.target, ricciTensor A.modelMetric y = 0 := by
    have hr := (SplitCone.mem_positiveRegion_iff x.val).mp x.property
    cases he : x.val.snd with
    | vertex => simp [he, EuclideanCone.radius] at hr
    | ray r z =>
      have heq : toLp 2 (x.val.fst, EuclideanCone.ray r z) = x.val := by
        apply WithLp.ofLp_injective
        exact Prod.ext rfl he.symm
      obtain ⟨_, C, _, hC⟩ := H x.val.fst r z
      rw [← heq]
      exact ⟨C, hC⟩
  choose A hA using HC
  exact SplitCone.nonempty_smoothAngularLink_of_model_charts (by omega) A hA

end DifferentialGeometry
