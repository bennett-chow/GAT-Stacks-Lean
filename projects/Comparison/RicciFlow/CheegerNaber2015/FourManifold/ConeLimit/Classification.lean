/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.Connected
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.RicciFlat

/-! The round three-link of the original noncollapsed, Ricci-flat cone limit. -/
noncomputable section
open Manifold Metric Filter Set WithLp MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure FourManifold
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

local notation "V₄" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- In a noncollapsed limit with Ricci norm tending to zero and four transverse
dimensions, the actual smooth angular three-manifold is a round spherical space form.
The diffeomorphism preserves the metric induced by the original limit. -/
theorem exists_round_threeLink_of_ricci_norm_decay {n : ℕ} (hn : 4 ≤ n)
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
    ∃ S : SplitCone.SmoothAngularLink n (n - 4) 3 Z,
      letI := S.linkAtlas
      letI := S.linkManifold
      ∃ Q : RoundSphereQuotient.{0,0} V₄ 3, ∃ e : Z ≃ₘ⟮𝓡 3, 𝓡 3⟯ Q.Q,
        Diffeomorph.pullbackMetricCross Q.gQuot e = S.linkMetric := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  obtain ⟨S⟩ := nonempty_smooth_threeLink_of_ricci_norm_decay hn M g hg p hδ hRic hv b hvol hlim
  let := S.linkAtlas
  let := S.linkManifold
  let := connectedSpace_threeLink_of_ricci_norm_decay hn M g hg p hδ hRic hv b hvol hlim
  have hR (x : SplitCone.positiveRadius × Z) (v w) :
      ricciTensor (smoothConeMetric S.linkMetric) x v w = 0 := by
    rw [SplitCone.ricciTensor_smoothConeMetric_threeLink_eq_zero S (by omega) x]; rfl
  obtain ⟨Q, e, he⟩ := PDE.RicciFlow.Perelman.KappaSolutions.exists_roundSphereQuotient_metric
    inferInstance inferInstance inferInstance (show Module.finrank ℝ (Euc 3) = 3 by simp)
    S.linkMetric 1 zero_lt_one (fun x v w => by
      simpa only [one_mul, S.linkMetric.symm x w v] using
        (curvature_one_of_ricciFlat_smoothCone S.linkMetric hR x v w w v))
  refine ⟨S, Q, e, ?_⟩
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [Diffeomorph.pullbackMetricCross_inner, he, one_mul]

end DifferentialGeometry
