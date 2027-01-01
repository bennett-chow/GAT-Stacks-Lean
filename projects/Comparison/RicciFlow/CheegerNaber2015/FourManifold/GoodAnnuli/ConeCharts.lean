/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.ModelCharts
import RicciFlow.CheegerNaber2015.FourManifold.GoodAnnuli.MovingPoints
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.ChartScale

/-! Regularity at the actual prescribed moving points on a four-dimensional conical annulus. -/
noncomputable section
open Manifold Filter Set Metric MeasureTheory WithLp
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry.FourManifold
open Geometry.Riemannian Geometry.Riemannian.BonnetMyers Geometry.Riemannian.VolumeComparison
  Geometry.Curvature Tensor0SBundle Integral.Measure HarmonicRadius
local notation "E" => EuclideanSpace ℝ (Fin 4)
variable (M : ℕ → Type) [∀ i, TopologicalSpace (M i)] [∀ i, ChartedSpace E (M i)]
  [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
  [∀ i, T2Space (TangentBundle (𝓡 4) (M i))] [∀ i, SigmaCompactSpace (M i)]
  [∀ i, ConnectedSpace (M i)]

/-- An arbitrary preassigned sequence of points with normalized distances in [1/2,2]
has genuine harmonic charts of a common positive radius along a subsequence. -/
theorem exists_chart_subseq_on_conical_annulus
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p q : ∀ i, M i) {δ : ℕ → ℝ} (hδ : Tendsto δ atTop (𝓝 0))
    (hRic : ∀ i z, Real.sqrt (normSq0S (g i) z 2 (metricRicciAt (g i) z)) ≤ δ i)
    (hb : ∀ i, δ i ≤ 3) {v : ℝ} (hv : 0 < v) {Z : Type} [MetricSpace Z] [CompactSpace Z] :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
    letI : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
    (∀ i, ENNReal.ofReal v ≤ riemannianVolumeMeasure (𝓡 4) (M i) (g i)
      (riemannianBallOf (g i) (p i) 1)) →
    (∀ i, 1 / 2 ≤ dist (q i) (p i) ∧ dist (q i) (p i) ≤ 2) →
    TendstoPointedGromovHausdorff M p (SplitCone.vertex : SplitCone 0 Z) →
    ∃ (σ : ℕ → ℕ) (a : ℝ), StrictMono σ ∧ 0 < a ∧
      ∀ᶠ i in atTop, HasEllipticChart (g (σ i)) (1/2) 2 (q (σ i)) a := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hdist hlim
  obtain ⟨σ, y, hσ, hy, _, hq⟩ := hlim.exists_subseq_at_annular_points hdist
  have hr : 0 < y.snd.radius := by
    have he : (SplitCone.zeroIsometry Z) SplitCone.vertex = EuclideanCone.vertex := rfl
    rw [← (SplitCone.zeroIsometry Z).dist_eq, he, EuclideanCone.dist_vertex_right] at hy
    exact (by norm_num : (0 : ℝ) < 1/2).trans_le hy
  have ht : IsTangentCone y (0 : E) := by
    cases he : y.snd with
    | vertex => simp [he, EuclideanCone.radius] at hr
    | ray t z =>
      have h := exists_ricciFlat_modelChart_off_codimensionFour_axis (n := 4) le_rfl
        M g hg p hδ (.of_forall hRic) hv SplitCone.vertex (.of_forall hvol) hlim y.fst t z
      have heq : toLp 2 (y.fst, EuclideanCone.ray t z) = y := by
        apply WithLp.ofLp_injective
        exact Prod.ext rfl he.symm
      exact heq ▸ h.1
  obtain ⟨a, ha, _, H⟩ := eventually_hasEllipticChart_of_euclidean_tangent (by decide : 2 ≤ 4)
    (fun i => M (σ i)) (fun i => g (σ i)) (fun i => hg (σ i)) (fun i => q (σ i))
    (fun i z => (hRic _ z).trans (hb _)) y ht hq
  exact ⟨σ, a, hσ, ha, H⟩

end DifferentialGeometry.FourManifold
