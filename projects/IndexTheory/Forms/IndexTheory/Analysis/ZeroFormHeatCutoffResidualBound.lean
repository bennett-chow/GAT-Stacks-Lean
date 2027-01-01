import IndexTheory.Analysis.ScalarHeatKernelOffDiagonalJets
import IndexTheory.Analysis.ZeroFormHodgeCutoffBound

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

/-- Both the actual zero-form heat cutoff error and its Hodge Laplacian decay
at every prescribed polynomial rate between disjoint closed sets. -/
theorem exists_zeroFormHeat_cutoff_residual_offDiagonal_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B) (p : ℕ) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ x ∈ A, ∀ y ∈ B,
        let α := DifferentialForm.ofFunction (scalarHeatKernelColumn g t ht y).toFun
          (scalarHeatKernelColumn g t ht y).smooth
        let R := metricHodgeLaplacianZeroForm g o (χ • α) -
          χ • metricHodgeLaplacianZeroForm g o α
        metricExteriorInnerAt g x (R x) (R x) ≤ (C * t ^ p) ^ 2 ∧
        metricExteriorInnerAt g x (metricHodgeLaplacianZeroForm g o R x)
          (metricHodgeLaplacianZeroForm g o R x) ≤ (C * t ^ p) ^ 2 := by
  classical
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C₀, hC₀, hR⟩ := exists_zeroFormHodgeLaplacian_cutoff_commutator_firstOrder_jet_bound g o χ
  obtain ⟨C₁, hC₁, hL⟩ := exists_zeroFormHodgeLaplacian_cutoff_commutator_jet_bound g o χ
  choose D hD hb using fun i : ℕ =>
    exists_scalarHeatKernelColumn_covariantDerivative_offDiagonal_bound g hEnorm o W hA hB hAB i p
  let C := max C₀ C₁ * ∑ i ∈ Finset.range 4, D i ^ 2
  have hC : 0 ≤ C := mul_nonneg (hC₀.trans (le_max_left _ _))
    (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun t ht ht1 x hx y hy => ?_⟩
  dsimp only
  let α := DifferentialForm.ofFunction (scalarHeatKernelColumn g t ht y).toFun
          (scalarHeatKernelColumn g t ht y).smooth
  let F : ℕ → ℝ := fun i => riemannianFiberNormSq g 0 (0 + i) x
    ((iteratedCovGrad g 0 0 i (smoothFormToTensor g α)).toSection x)
  have hF (i : ℕ) : 0 ≤ F i := riemannianFiberNormSq_nonneg g 0 (0 + i) x _
  have hsum : (∑ i ∈ Finset.range 4, F i) ≤
      (∑ i ∈ Finset.range 4, D i ^ 2) * (t ^ p) ^ 2 := by
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hh := hb i t ht ht1 x hx y hy
    simpa only [F, α, smoothFormToTensor_ofFunction_eq_scalarCcLift, mul_pow] using hh
  have h24 : (∑ i ∈ Finset.range 2, F i) ≤ ∑ i ∈ Finset.range 4, F i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
    intro i _ _
    exact hF i
  have hbound (D₀ : ℝ) (hD₀ : D₀ ≤ max C₀ C₁) :
      D₀ * ∑ i ∈ Finset.range 4, F i ≤ (Real.sqrt C * t ^ p) ^ 2 := by
    calc
      _ ≤ max C₀ C₁ * ∑ i ∈ Finset.range 4, F i :=
        mul_le_mul_of_nonneg_right hD₀ (Finset.sum_nonneg fun i _ => hF i)
      _ ≤ max C₀ C₁ * ((∑ i ∈ Finset.range 4, D i ^ 2) * (t ^ p) ^ 2) :=
        mul_le_mul_of_nonneg_left hsum (hC₀.trans (le_max_left _ _))
      _ = _ := by simp only [mul_pow, Real.sq_sqrt hC]; dsimp [C]; ring
  exact ⟨(hR α x).trans ((mul_le_mul_of_nonneg_left h24 hC₀).trans
      (hbound C₀ (le_max_left _ _))),
    (hL α x).trans (hbound C₁ (le_max_right _ _))⟩

end IndexTheory.Analysis
