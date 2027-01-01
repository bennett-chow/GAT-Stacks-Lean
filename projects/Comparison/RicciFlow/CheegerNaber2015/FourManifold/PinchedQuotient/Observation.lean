/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import RicciFlow.CheegerNaber2015.FourManifold.QuotientCone.OrbitRays
import RicciFlow.CheegerNaber2015.CodimensionTwo.LocalRegularity.ModelBalls
import RicciFlow.CheegerNaber2015.Laplacian.Geometry.Metric.Geodesic

/-! Marked comparison and compact Gromov–Hausdorff distance on exact quotient observation balls. -/
noncomputable section
open Metric Set Manifold Filter
open scoped ContDiff Manifold NNReal Topology
namespace DifferentialGeometry.FourManifold
open DifferentialGeometry.Geometry Geometry.Riemannian Geometry.Riemannian.BonnetMyers
local notation "V₄" => EuclideanSpace ℝ (Fin 4)
private local instance : Fact (Module.finrank ℝ V₄ = 3+1) := ⟨by simp⟩

/-- Closed quotient balls are compact images of closed Euclidean balls. -/
theorem properSpace_euclideanOrbitSpace {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [ProperSpace V] (Γ : Subgroup (V ≃ₗᵢ[ℝ] V)) [Fintype Γ] :
    ProperSpace (euclideanOrbitSpace Γ) := by
  constructor
  intro x r
  obtain ⟨y,rfl⟩ := orbitProjection_surjective Γ x
  rw [← image_closedBall_orbitProjection]
  have h : LipschitzWith 1 (orbitProjection Γ) :=
    LipschitzWith.of_dist_le_mul fun a b => by simpa using dist_orbitProjection_le Γ a b
  exact (isCompact_closedBall y r).image h.continuous

/-- Both the marked finite-ball map and the ordinary compact GH distance use the
same exact radius and the same realized round quotient. -/
def HasRoundQuotientApproximation {M : Type*} [TopologicalSpace M] [ChartedSpace V₄ M]
    [IsManifold (𝓡 4) ∞ M] [T2Space M] [SigmaCompactSpace M] [ConnectedSpace M]
    (g : SmoothRiemannianMetric (𝓡 4) M) (hg : RiemannianMetricComplete g) (x : M)
    (Q : RoundSphereQuotient V₄ 3) (R : ℝ≥0) (ε : ℝ) : Prop :=
  letI : TopologicalSpace.MetrizableSpace M := Manifold.metrizableSpace (𝓡 4) M
  letI : PseudoMetricSpace M := g.toPseudoMetricSpace
  letI : MetricSpace M := .ofT0PseudoMetricSpace M
  letI : ProperSpace M := hg.properSpace_toPseudoMetricSpace
  letI := deckFintype Q
  letI := properSpace_euclideanOrbitSpace Q.ρ.range
  ghDistClosedBalls x (orbitProjection Q.ρ.range 0) R < ε ∧
    ∃ f : closedBall x R → closedBall (orbitProjection Q.ρ.range 0) R,
      IsBasedBallApproximation R.property f ε

/-- Pointed convergence gives the marked and unmarked finite-radius tests together. -/
theorem eventually_roundQuotientApproximation (M : ℕ → Type*) [∀ i, TopologicalSpace (M i)]
    [∀ i, ChartedSpace V₄ (M i)] [∀ i, IsManifold (𝓡 4) ∞ (M i)] [∀ i, T2Space (M i)]
    [∀ i, SigmaCompactSpace (M i)] [∀ i, ConnectedSpace (M i)]
    (g : ∀ i, SmoothRiemannianMetric (𝓡 4) (M i)) (hg : ∀ i, RiemannianMetricComplete (g i))
    (p : ∀ i, M i) (Q : RoundSphereQuotient V₄ 3) {R : ℝ≥0} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    letI : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
    letI : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
    letI := deckFintype Q
    TendstoPointedGromovHausdorff M p (orbitProjection Q.ρ.range 0) →
      ∀ᶠ i in atTop, HasRoundQuotientApproximation (g i) (hg i) (p i) Q R ε := by
  let : ∀ i, TopologicalSpace.MetrizableSpace (M i) := fun _ => Manifold.metrizableSpace (𝓡 4) _
  let : ∀ i, PseudoMetricSpace (M i) := fun i => (g i).toPseudoMetricSpace
  let : ∀ i, MetricSpace (M i) := fun i => .ofT0PseudoMetricSpace (M i)
  let : ∀ i, ProperSpace (M i) := fun i => (hg i).properSpace_toPseudoMetricSpace
  let := deckFintype Q
  let := properSpace_euclideanOrbitSpace Q.ρ.range
  intro H
  let d := min (ε/10) (R:ℝ)
  have hd : 0 < d := lt_min (by positivity) hR
  have hdε : d ≤ ε/10 := min_le_left _ _
  have hdR : d ≤ R := min_le_right _ _
  filter_upwards [H.eventually_ballCorrespondence (R := R+d) (by positivity) hd] with i hi
  obtain ⟨f,hf⟩ := hi.some.exists_based_ballMap (R := (R:ℝ)) R.property (by linarith) hdR le_rfl
    (exists_constant_speed_path (g i) (hg i) (p i))
  exact ⟨hf.ghDistClosedBalls_le.trans_lt (by linarith),f,hf.mono (by linarith)⟩

end DifferentialGeometry.FourManifold
