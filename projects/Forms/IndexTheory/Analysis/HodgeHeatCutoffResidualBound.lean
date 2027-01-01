import IndexTheory.Analysis.OneFormHeatKernelOffDiagonalJets
import IndexTheory.Analysis.TwoFormHeatKernelOffDiagonalJets
import IndexTheory.Analysis.HodgeLaplacianCutoffBound

/-! # Off-diagonal decay of the actual Hodge heat cutoff error and its Laplacian -/
noncomputable section
open Bundle Manifold Set DifferentialGeometry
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
private abbrev errorTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [errorTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- Both the actual one-form heat cutoff error and its Hodge Laplacian decay
at every prescribed polynomial rate between disjoint closed sets, uniformly in
the input Whitney covector. -/
theorem exists_oneFormHeat_cutoff_residual_offDiagonal_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ x ∈ A, ∀ y ∈ B, ∀ β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 1]→L[ℝ] ℝ,
        let α := oneFormHeatKernelColumn g o t ht y (W.ρ 1 y β)
        let R := metricHodgeLaplacianOneForm g o (χ • α) -
          χ • metricHodgeLaplacianOneForm g o α
        metricExteriorInnerAt g x (R x) (R x) ≤ (C * t ^ p * ‖β‖) ^ 2 ∧
        metricExteriorInnerAt g x (metricHodgeLaplacianOneForm g o R x)
          (metricHodgeLaplacianOneForm g o R x) ≤ (C * t ^ p * ‖β‖) ^ 2 := by
  classical
  obtain ⟨C₀, hC₀, hR⟩ := exists_oneFormHodgeLaplacian_cutoff_commutator_firstOrder_jet_bound g o χ
  obtain ⟨C₁, hC₁, hL⟩ := exists_oneFormHodgeLaplacian_cutoff_commutator_jet_bound g o χ
  choose D hD hb using fun i : ℕ =>
    exists_oneFormHeatKernelColumn_covariantDerivative_offDiagonal_bound g hEnorm o W hA hB hAB i p
  let C := max C₀ C₁ * ∑ i ∈ Finset.range 4, D i ^ 2
  have hC : 0 ≤ C := mul_nonneg (hC₀.trans (le_max_left _ _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun t ht ht1 x hx y hy β => ?_⟩
  dsimp only
  let α := oneFormHeatKernelColumn g o t ht y (W.ρ 1 y β)
  let F : ℕ → ℝ := fun i => riemannianFiberNormSq g 0 (1 + i) x
    ((iteratedCovGrad g 0 1 i (smoothFormToTensor g α)).toSection x)
  have hF (i : ℕ) : 0 ≤ F i := riemannianFiberNormSq_nonneg g 0 (1 + i) x _
  have hsum : (∑ i ∈ Finset.range 4, F i) ≤
      (∑ i ∈ Finset.range 4, D i ^ 2) * (t ^ p * ‖β‖) ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact (hb i t ht ht1 x hx y hy β).trans_eq (by ring)
  have h24 : (∑ i ∈ Finset.range 2, F i) ≤ ∑ i ∈ Finset.range 4, F i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ _
    exact hF i
  have hbound (D₀ : ℝ) (hD₀ : D₀ ≤ max C₀ C₁) :
      D₀ * ∑ i ∈ Finset.range 4, F i ≤ (Real.sqrt C * t ^ p * ‖β‖) ^ 2 := by
    calc
      _ ≤ max C₀ C₁ * ∑ i ∈ Finset.range 4, F i :=
        mul_le_mul_of_nonneg_right hD₀ (Finset.sum_nonneg fun i _ => hF i)
      _ ≤ max C₀ C₁ * ((∑ i ∈ Finset.range 4, D i ^ 2) * (t ^ p * ‖β‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (hC₀.trans (le_max_left _ _))
      _ = _ := by simp only [mul_pow, Real.sq_sqrt hC]; dsimp [C]; ring
  exact ⟨(hR α x).trans ((mul_le_mul_of_nonneg_left h24 hC₀).trans
      (hbound C₀ (le_max_left _ _))),
    (hL α x).trans (hbound C₁ (le_max_right _ _))⟩

/-- Both the actual two-form heat cutoff error and its Hodge Laplacian decay
at every prescribed polynomial rate between disjoint closed sets, uniformly in
the input Whitney covector. -/
theorem exists_twoFormHeat_cutoff_residual_offDiagonal_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ x ∈ A, ∀ y ∈ B, ∀ β : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 2]→L[ℝ] ℝ,
        let α := twoFormHeatKernelColumn g o t ht y (W.ρ 2 y β)
        let R := metricHodgeLaplacianTwoForm g o (χ • α) -
          χ • metricHodgeLaplacianTwoForm g o α
        metricExteriorInnerAt g x (R x) (R x) ≤ (C * t ^ p * ‖β‖) ^ 2 ∧
        metricExteriorInnerAt g x (metricHodgeLaplacianTwoForm g o R x)
          (metricHodgeLaplacianTwoForm g o R x) ≤ (C * t ^ p * ‖β‖) ^ 2 := by
  classical
  obtain ⟨C₀, hC₀, hR⟩ := exists_twoFormHodgeLaplacian_cutoff_commutator_firstOrder_jet_bound g o χ
  obtain ⟨C₁, hC₁, hL⟩ := exists_twoFormHodgeLaplacian_cutoff_commutator_jet_bound g o χ
  choose D hD hb using fun i : ℕ =>
    exists_twoFormHeatKernelColumn_covariantDerivative_offDiagonal_bound g hEnorm o W hA hB hAB i p
  let C := max C₀ C₁ * ∑ i ∈ Finset.range 4, D i ^ 2
  have hC : 0 ≤ C := mul_nonneg (hC₀.trans (le_max_left _ _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun t ht ht1 x hx y hy β => ?_⟩
  dsimp only
  let α := twoFormHeatKernelColumn g o t ht y (W.ρ 2 y β)
  let F : ℕ → ℝ := fun i => riemannianFiberNormSq g 0 (2 + i) x
    ((iteratedCovGrad g 0 2 i (smoothFormToTensor g α)).toSection x)
  have hF (i : ℕ) : 0 ≤ F i := riemannianFiberNormSq_nonneg g 0 (2 + i) x _
  have hsum : (∑ i ∈ Finset.range 4, F i) ≤
      (∑ i ∈ Finset.range 4, D i ^ 2) * (t ^ p * ‖β‖) ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact (hb i t ht ht1 x hx y hy β).trans_eq (by ring)
  have h24 : (∑ i ∈ Finset.range 2, F i) ≤ ∑ i ∈ Finset.range 4, F i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ _
    exact hF i
  have hbound (D₀ : ℝ) (hD₀ : D₀ ≤ max C₀ C₁) :
      D₀ * ∑ i ∈ Finset.range 4, F i ≤ (Real.sqrt C * t ^ p * ‖β‖) ^ 2 := by
    calc
      _ ≤ max C₀ C₁ * ∑ i ∈ Finset.range 4, F i :=
        mul_le_mul_of_nonneg_right hD₀ (Finset.sum_nonneg fun i _ => hF i)
      _ ≤ max C₀ C₁ * ((∑ i ∈ Finset.range 4, D i ^ 2) * (t ^ p * ‖β‖) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (hC₀.trans (le_max_left _ _))
      _ = _ := by simp only [mul_pow, Real.sq_sqrt hC]; dsimp [C]; ring
  exact ⟨(hR α x).trans ((mul_le_mul_of_nonneg_left h24 hC₀).trans
      (hbound C₀ (le_max_left _ _))),
    (hL α x).trans (hbound C₁ (le_max_right _ _))⟩

end IndexTheory.Analysis
