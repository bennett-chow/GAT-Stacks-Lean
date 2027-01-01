import IndexTheory.Analysis.OneFormHeatCutoffKernels
import IndexTheory.Analysis.TwoFormHeatCutoffKernels
import IndexTheory.Analysis.HodgeHeatCutoffResidualGlobalBound
import IndexTheory.Geometry.WhitneyFormMetricBound
import IndexTheory.Analysis.HodgeLaplacianLocality

/-! # Uniform operator-norm decay of actual heat cutoff residuals -/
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
private abbrev cutoffOperatorTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [cutoffOperatorTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual heat cutoff residual and its Laplacian decay uniformly in Whitney
operator norm, at every prescribed polynomial order away from the transition set. -/
theorem exists_oneFormHeat_cutoff_residual_operator_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hχ : ∀ x ∉ A, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, χ y = c) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ x : M, ∀ y ∈ B,
      ‖oneFormHeatCutoffResidualKernel g o W χ t x y‖ ≤ C * t ^ p ∧
      ‖oneFormHeatCutoffResidualLaplacianKernel g o W χ t x y‖ ≤ C * t ^ p := by
  obtain ⟨C, hC, hb⟩ := exists_oneFormHeat_cutoff_residual_global_bound
    g hEnorm o W χ hA hB hAB hχ p
  obtain ⟨Cι, hCι, hι⟩ := W.exists_norm_ι_le g 1
  refine ⟨Cι * C, mul_nonneg hCι hC, fun t ht ht1 x y hy => ?_⟩
  have hCp : 0 ≤ Cι * C * t ^ p := by positivity
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ hCp
    intro b
    rw [oneFormHeatCutoffResidualKernel_apply g o W χ ht]
    change ‖W.ι 1 x _‖ ≤ _
    have hsq := (hb t ht ht1 x y hy b).1
    have hs := Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    calc
      _ ≤ Cι * Real.sqrt _ := hι x _
      _ ≤ Cι * (C * t ^ p * ‖b‖) := mul_le_mul_of_nonneg_left hs hCι
      _ = (Cι * C * t ^ p) * ‖b‖ := by ring
  · apply ContinuousLinearMap.opNorm_le_bound _ hCp
    intro b
    rw [oneFormHeatCutoffResidualLaplacianKernel_apply g o W χ ht]
    change ‖W.ι 1 x _‖ ≤ _
    have hsq := (hb t ht ht1 x y hy b).2
    have hs := Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    calc
      _ ≤ Cι * Real.sqrt _ := hι x _
      _ ≤ Cι * (C * t ^ p * ‖b‖) := mul_le_mul_of_nonneg_left hs hCι
      _ = (Cι * C * t ^ p) * ‖b‖ := by ring

/-- The actual heat cutoff residual and its Laplacian decay uniformly in Whitney
operator norm, at every prescribed polynomial order away from the transition set. -/
theorem exists_twoFormHeat_cutoff_residual_operator_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    (χ : C^∞⟮𝓘(ℝ, E), M; ℝ⟯) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hχ : ∀ x ∉ A, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, χ y = c) (p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ x : M, ∀ y ∈ B,
      ‖twoFormHeatCutoffResidualKernel g o W χ t x y‖ ≤ C * t ^ p ∧
      ‖twoFormHeatCutoffResidualLaplacianKernel g o W χ t x y‖ ≤ C * t ^ p := by
  obtain ⟨C, hC, hb⟩ := exists_twoFormHeat_cutoff_residual_global_bound
    g hEnorm o W χ hA hB hAB hχ p
  obtain ⟨Cι, hCι, hι⟩ := W.exists_norm_ι_le g 2
  refine ⟨Cι * C, mul_nonneg hCι hC, fun t ht ht1 x y hy => ?_⟩
  have hCp : 0 ≤ Cι * C * t ^ p := by positivity
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ hCp
    intro b
    rw [twoFormHeatCutoffResidualKernel_apply g o W χ ht]
    change ‖W.ι 2 x _‖ ≤ _
    have hsq := (hb t ht ht1 x y hy b).1
    have hs := Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    calc
      _ ≤ Cι * Real.sqrt _ := hι x _
      _ ≤ Cι * (C * t ^ p * ‖b‖) := mul_le_mul_of_nonneg_left hs hCι
      _ = (Cι * C * t ^ p) * ‖b‖ := by ring
  · apply ContinuousLinearMap.opNorm_le_bound _ hCp
    intro b
    rw [twoFormHeatCutoffResidualLaplacianKernel_apply g o W χ ht]
    change ‖W.ι 2 x _‖ ≤ _
    have hsq := (hb t ht ht1 x y hy b).2
    have hs := Real.sqrt_le_iff.mpr ⟨by positivity, hsq⟩
    calc
      _ ≤ Cι * Real.sqrt _ := hι x _
      _ ≤ Cι * (C * t ^ p * ‖b‖) := mul_le_mul_of_nonneg_left hs hCι
      _ = (Cι * C * t ^ p) * ‖b‖ := by ring

end IndexTheory.Analysis
