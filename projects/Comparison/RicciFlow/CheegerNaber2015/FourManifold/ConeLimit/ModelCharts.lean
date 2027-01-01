/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.OffAxis.LimitTangent
import RicciFlow.CheegerNaber2015.ConeExclusion.OffAxis.SmoothTangentPoint
import RicciFlow.CheegerNaber2015.ConeExclusion.Conclusion.Tangent
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.Submersion

/-! Smooth Ricci-flat charts at all off-axis points under the original assumptions of Theorem
8.6. -/
noncomputable section
open Manifold Metric Filter Set WithLp MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

/-- Under a codimension-four split cone limit with vanishing original Ricci curvature,
every off-axis point of the limit has a smooth Ricci-flat chart recovering ambient distances. -/
theorem exists_ricciFlat_modelChart_off_codimensionFour_axis {n : ℕ} (hn : 4 ≤ n)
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
    ∀ (a : Euc (n - 4)) (r : Ioi (0 : ℝ)) (z : Z),
      let x := toLp 2 (a, EuclideanCone.ray r z)
      IsTangentCone x (0 : Euc n) ∧ ∃ A : RiemannianModelChart n x, A.chart x = 0 ∧
        ∀ y ∈ A.chart.target, ricciTensor A.modelMetric y = 0 := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim a r z
  let x : SplitCone (n - 4) Z := toLp 2 (a, EuclideanCone.ray r z)
  have hd : (0 : ℝ) < (n - 1 : ℕ) := by exact_mod_cast (show 0 < n - 1 by omega)
  obtain ⟨φ, hφ, H⟩ := extraction_forall_of_eventually fun _ : ℕ =>
    (hvol.and hRic).and (hδ.eventually_lt_const hd)
  have hnorm i y := ((H i).1.2 y).trans (H i).2.le
  have hx : x ∉ singularStratum (n - 4) _ := by
    apply (notMem_singularStratum_iff_tangent_splitCone _ _).mpr
    exact exists_split_tangent_at_offAxis_limit (by omega : 0 < n) hv (n - 4)
      (fun i => M (φ i)) (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => p (φ i))
      (fun i => ricciBoundedBelow_of_metricRicci_norm_le _ _ (hnorm i))
      (fun i => (H i).1.1) b (hlim.comp hφ.tendsto_atTop) a r z
  have ht := exists_euclidean_tangent_off_codimension_four_stratum hn (fun i => M (φ i))
    (fun i => g (φ i)) (fun i => hg (φ i)) (fun i => p (φ i)) hv hnorm b x hx
    (fun i => (H i).1.1) (hlim.comp hφ.tendsto_atTop)
  exact ⟨ht, exists_ricciFlat_modelChart_of_euclidean_tangent (by omega)
    M g hg p hδ hRic b x ht hlim⟩

end DifferentialGeometry
