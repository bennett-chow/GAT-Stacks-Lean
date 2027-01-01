/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.ConeLimit.Classification
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.Isometry

/-! Classification of the original transverse metric space as a based Euclidean orbit space. -/
noncomputable section
open Manifold Metric Filter Set WithLp MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Curvature Tensor0SBundle
  Integral.Measure FourManifold
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)

local notation "V₄" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V₄ = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩

/-- In codimension four the complete transverse metric cone, including its vertex,
is isometric to the finite orthogonal quotient of ℝ⁴ associated to its actual round link. -/
theorem exists_orbit_isometry_of_codimensionFour_cone_limit {n : ℕ} (hn : 4 ≤ n)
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
        Diffeomorph.pullbackMetricCross Q.gQuot e = S.linkMetric ∧
          letI := deckFintype Q
          ∃ F : EuclideanCone Z ≃ᵢ euclideanOrbitSpace Q.ρ.range,
            F .vertex = orbitProjection Q.ρ.range 0 ∧ ∀ (r : Ioi (0 : ℝ)) z,
              F (.ray r z) = quotientRay Q ⟨r.val,r.property⟩ (e z) := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  obtain ⟨S,Q,e,he⟩ := exists_round_threeLink_of_ricci_norm_decay hn M g hg p hδ hRic hv b hvol hlim
  let := S.linkAtlas
  let := S.linkManifold
  let := deckFintype Q
  let : NeZero (Module.finrank ℝ (Euc n)) := ⟨by simp; omega⟩
  exact ⟨S,Q,e,he,S.exists_transverse_orbit_isometry (by omega)
    (exists_geodesic_of_complete_riemannian_pointed_limit M g hg p b hlim) Q e he⟩

end DifferentialGeometry
