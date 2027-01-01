import IndexTheory.Analysis.OneFormHeatKernelOffDiagonalJets
import IndexTheory.Analysis.TwoFormHeatKernelOffDiagonalJets
import IndexTheory.Analysis.HodgeHeatCutoffResidualBound
import IndexTheory.Analysis.HodgeLaplacianLocality

/-! # Off-diagonal decay of the actual Hodge heat cutoff error and its Laplacian -/
noncomputable section
open Bundle Manifold Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetric DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
private abbrev globalErrorTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [globalErrorTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- If a cutoff is locally constant off a closed transition set disjoint from
the source set, its actual heat commutator and iterated Laplacian satisfy a
uniform bound over the whole output manifold. -/
theorem exists_oneFormHeat_cutoff_residual_global_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hχ : ∀ x ∉ A, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, χ y = c) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ x : M, ∀ y ∈ B, ∀ β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ,
        let α := oneFormHeatKernelColumn g o t ht y (W.ρ 1 y β)
        let R := metricHodgeLaplacianOneForm g o (χ • α) -
          χ • metricHodgeLaplacianOneForm g o α
        metricExteriorInnerAt g x (R x) (R x) ≤ (C * t ^ p * ‖β‖) ^ 2 ∧
        metricExteriorInnerAt g x (metricHodgeLaplacianOneForm g o R x)
          (metricHodgeLaplacianOneForm g o R x) ≤ (C * t ^ p * ‖β‖) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_oneFormHeat_cutoff_residual_offDiagonal_bound
    g hEnorm o W χ hA hB hAB p
  refine ⟨C, hC, fun t ht ht1 x y hy β => ?_⟩
  by_cases hx : x ∈ A
  · exact hb t ht ht1 x hx y hy β
  obtain ⟨c, hc⟩ := hχ x hx
  dsimp only
  rw [metricHodgeLaplacianOneForm_laplacian_cutoff_commutator_eq_zero g o χ _ hc,
    metricHodgeLaplacianOneForm_cutoff_commutator_eq_zero g o χ _ hc]
  simp only [metricExteriorInnerAt_zero_left]
  exact ⟨sq_nonneg _, sq_nonneg _⟩

/-- If a cutoff is locally constant off a closed transition set disjoint from
the source set, its actual heat commutator and iterated Laplacian satisfy a
uniform bound over the whole output manifold. -/
theorem exists_twoFormHeat_cutoff_residual_global_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hχ : ∀ x ∉ A, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, χ y = c) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ x : M, ∀ y ∈ B, ∀ β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ,
        let α := twoFormHeatKernelColumn g o t ht y (W.ρ 2 y β)
        let R := metricHodgeLaplacianTwoForm g o (χ • α) -
          χ • metricHodgeLaplacianTwoForm g o α
        metricExteriorInnerAt g x (R x) (R x) ≤ (C * t ^ p * ‖β‖) ^ 2 ∧
        metricExteriorInnerAt g x (metricHodgeLaplacianTwoForm g o R x)
          (metricHodgeLaplacianTwoForm g o R x) ≤ (C * t ^ p * ‖β‖) ^ 2 := by
  obtain ⟨C, hC, hb⟩ := exists_twoFormHeat_cutoff_residual_offDiagonal_bound
    g hEnorm o W χ hA hB hAB p
  refine ⟨C, hC, fun t ht ht1 x y hy β => ?_⟩
  by_cases hx : x ∈ A
  · exact hb t ht ht1 x hx y hy β
  obtain ⟨c, hc⟩ := hχ x hx
  dsimp only
  rw [metricHodgeLaplacianTwoForm_laplacian_cutoff_commutator_eq_zero g o χ _ hc,
    metricHodgeLaplacianTwoForm_cutoff_commutator_eq_zero g o χ _ hc]
  simp only [metricExteriorInnerAt_zero_left]
  exact ⟨sq_nonneg _, sq_nonneg _⟩

end IndexTheory.Analysis
