import RicciFlow.CheegerNaber2015.CodimensionTwo.CalibratedChart.Replacements

/-! Original-manifold harmonic replacement using an arbitrary smooth Euclidean comparison. -/
universe u
noncomputable section
open Set Metric Manifold MeasureTheory
open scoped Manifold ContDiff Topology RealInnerProductSpace
namespace DifferentialGeometry
open DifferentialGeometry.Geometry Geometry.Operator Geometry.Connection
local notation:max "Euc" d:arg => EuclideanSpace ℝ (Fin d)
variable {F H : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ F H} [I.Boundaryless]

def HasEmbeddedDirichletEstimate (I : ModelWithCorners ℝ F H) (n : ℕ) (s r R : ℝ) : Prop :=
    ∃ C ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ε ≤ 1 / 2 → ∃ δ > (0 : ℝ),
      ∀ {M : Type u} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M],
      ∀ (g : SmoothRiemannianMetric I M) (Φ : PartialDiffeomorph (𝓡 n) I (Euc n) M ∞),
      ball (0 : Euc n) R ⊆ Φ.source →
      (∀ z ∈ ball (0 : Euc n) r, ∀ v w, |pullbackMetricCoefficients g Φ z v w - ⟪v,w⟫| ≤
        δ * ‖v‖ * ‖w‖) → ∀ j : Fin n, ∃ (w : M → ℝ) (v : Euc n → ℝ),
        ContMDiffOn I 𝓘(ℝ) ∞ w (Φ '' ball 0 R) ∧ ContDiffOn ℝ ∞ v (ball 0 r) ∧
        ContinuousOn v (closedBall 0 r) ∧ (∀ z ∈ sphere 0 r, v z = z j) ∧
        (∀ z ∈ closedBall 0 r, |v z| ≤ r) ∧ (∀ z ∈ closedBall (0 : Euc n) s,
          w (Φ z) = v z ∧ laplacian (LeviCivita g) g w (Φ z) = 0) ∧
        (∫ z in ball (0 : Euc n) r, ‖DeGiorgi.smoothGradField v z - EuclideanSpace.single j 1‖
          ^ (2 : ℝ)) ^ (1 / (2 : ℝ)) ≤ C * ε ∧
        (eLpNorm (fun z => v z - z j) 2 (volume.restrict (ball 0 r))).toReal ≤ C * ε

private theorem embeddedDirichletEstimate_of_finrank
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {n : ℕ} (hd : Module.finrank ℝ E = n) (hn : 2 ≤ n) {s r R : ℝ}
    (hr : 0 < r) (hsr : s < r) (hrR : r < R) : HasEmbeddedDirichletEstimate I n s r R := by
  subst n
  obtain ⟨C,hC,H⟩ := exists_replacements_in_calibrated_disk (I := I) (E := E) hn hr hsr hrR
  refine ⟨C,hC,fun ε hε he => ?_⟩
  obtain ⟨δ,hδ,Hδ⟩ := H ε hε he
  refine ⟨δ / 2, half_pos hδ,fun {M} _ _ _ _ g Φ hR hg => Hδ g Φ hR ?_⟩
  intro z hz i j
  have h := hg z hz (EuclideanSpace.single i 1) (EuclideanSpace.single j 1)
  have h' : |pullbackMetricCoefficients g Φ z (EuclideanSpace.single i 1)
      (EuclideanSpace.single j 1) - (1 : Matrix _ _ ℝ) i j| ≤ δ / 2 := by
    simpa [EuclideanSpace.inner_single_left, Matrix.one_apply] using h
  exact h'.trans_lt (half_lt_self hδ)

/-- Uniform pullback metric convergence on a fixed Euclidean comparison disk produces
original harmonic functions close to the Euclidean coordinates in the Dirichlet norm. -/
theorem exists_harmonic_replacements_in_embedded_disk {n : ℕ} (hn : 2 ≤ n) {s r R : ℝ}
    (hr : 0 < r) (hsr : s < r) (hrR : r < R) : HasEmbeddedDirichletEstimate I n s r R :=
  embeddedDirichletEstimate_of_finrank (E := Euc n) finrank_euclideanSpace_fin hn hr hsr hrR

end DifferentialGeometry
