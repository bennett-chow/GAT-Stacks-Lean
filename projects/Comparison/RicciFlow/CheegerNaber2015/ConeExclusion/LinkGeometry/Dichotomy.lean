/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkGeometry.EinsteinLimit
import RicciFlow.CheegerNaber2015.ConeExclusion.LinkConnectivity.Connected

/-! The global surface classification in the original noncollapsed limit of (5.13). -/
noncomputable section
open Manifold Metric Filter Set WithLp MeasureTheory
open scoped ContDiff Manifold Topology ENNReal
namespace DifferentialGeometry
open Geometry.Riemannian Geometry.Curvature Tensor0SBundle Integral.Measure
local notation:max "Euc" n:arg => EuclideanSpace ℝ (Fin n)
universe u

/-- The only remaining topological alternative to a round angular surface in (5.13)
is a real projective plane. The spherical alternative identifies the actual induced metric. -/
theorem round_or_projective_link_of_ricci_norm_decay {n : ℕ} (hn : 3 ≤ n)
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
    Nonempty (Z ≃ₜ Projectivization ℝ (Euc 3)) ∨
      ∃ S : SplitCone.SmoothSurfaceLink n (n - 3) Z,
        letI := S.linkAtlas
        letI := S.linkManifold
        letI : Fact (Module.finrank ℝ (Euc 3) = 2 + 1) := ⟨by simp⟩
        ∃ e : Z ≃ₘ⟮𝓡 2, 𝓡 2⟯ sphere (0 : Euc 3) 1,
          ∀ (x : Z) (u w : TangentSpace (𝓡 2) x),
            (Geometry.roundMetric (E := Euc 3) (n := 2)).inner (e x)
            (mfderiv (𝓡 2) (𝓡 2) e x u) (mfderiv (𝓡 2) (𝓡 2) e x w) = S.linkMetric.inner x u w := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) :=
    fun i => Manifold.metrizableSpace (𝓡 n) (M i)
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MeasurableSpace (M i) := fun i => borel (M i)
  let : ∀ i, BorelSpace (M i) := fun _ => ⟨rfl⟩
  intro hvol hlim
  classical
  by_cases hp : Nonempty (Z ≃ₜ Projectivization ℝ (Euc 3))
  · exact Or.inl hp
  let := connectedSpace_link_of_ricci_norm_decay hn M g hg p hδ hRic hv b hvol hlim
  obtain ⟨S, hS⟩ := exists_einstein_surface_link_of_ricci_norm_decay hn M g hg p hδ hRic hv b
    hvol hlim
  let := S.linkAtlas
  let := S.linkManifold
  exact Or.inr ⟨S, Geometry.exists_round_surface_isometry_of_not_projective S.linkMetric
    (by simp) hS hp⟩

end DifferentialGeometry
