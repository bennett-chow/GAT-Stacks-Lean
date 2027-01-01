import IndexTheory.Analysis.ZeroFormHeatCutoffKernels
import IndexTheory.Analysis.ZeroFormHeatResidualGlobal
import IndexTheory.Geometry.WhitneyFormMetricBound

/-! # Uniform operator-norm decay of the actual scalar heat cutoff error -/
noncomputable section
open Bundle Manifold Set Filter Topology DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetric DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open scoped Manifold ContDiff BigOperators
namespace IndexTheory.Analysis
section Algebra
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
private theorem zeroCutoff_smul (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯) (a : ℝ)
    (α : DifferentialForm 𝓘(ℝ,E) M 0) : χ • (a • α) = a • (χ • α) := by
  apply ContMDiffSection.ext
  intro x
  apply ContinuousAlternatingMap.ext
  intro v
  change χ x * (a * α x v) = a * (χ x * α x v)
  ring
end Algebra
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ,E) ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ,E) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ,E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ,E) M] [CompleteSpace M]
private abbrev zeroCutoffOperatorTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ,E) x)
variable [zeroCutoffOperatorTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- The actual scalar heat cutoff residual and its Hodge Laplacian decay uniformly
in Whitney operator norm at every prescribed polynomial order. -/
theorem exists_zeroFormHeat_cutoff_residual_operator_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ,E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ,E) M 4) (W : Whitney.Data E M)
    (χ : C^∞⟮𝓘(ℝ,E), M; ℝ⟯) {A B : Set M}
    (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (hχ : ∀ x ∉ A, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, χ y = c) (p : ℕ) :
    let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → t ≤ 1 → ∀ x : M, ∀ y ∈ B,
      ‖zeroFormHeatCutoffResidualKernel g W χ t x y‖ ≤ C * t ^ p ∧
      ‖zeroFormHeatCutoffResidualLaplacianKernel g W χ t x y‖ ≤ C * t ^ p := by
  let : NeZero (Module.finrank ℝ E) := ⟨by rw [o.dimension_eq]; decide⟩
  obtain ⟨C,hC,hb⟩ := exists_zeroFormHeat_cutoff_residual_global_bound
    g hEnorm o W χ hA hB hAB hχ p
  obtain ⟨Cι,hCι,hι⟩ := W.exists_norm_ι_le g 0
  refine ⟨Cι*C,mul_nonneg hCι hC,fun t ht ht1 x y hy => ?_⟩
  let α := DifferentialForm.ofFunction (scalarHeatKernelColumn g t ht y).toFun
    (scalarHeatKernelColumn g t ht y).smooth
  let R := metricHodgeLaplacianZeroForm g o (χ • α) -
    χ • metricHodgeLaplacianZeroForm g o α
  have hR : ‖W.ι 0 x (R x)‖ ≤ Cι * C * t^p := by
    have hs := Real.sqrt_le_iff.mpr ⟨by positivity,(hb t ht ht1 x y hy).1⟩
    exact (hι x (R x)).trans ((mul_le_mul_of_nonneg_left hs hCι).trans_eq (by ring))
  have hRL : ‖W.ι 0 x (metricHodgeLaplacianZeroForm g o R x)‖ ≤ Cι * C * t^p := by
    have hs := Real.sqrt_le_iff.mpr ⟨by positivity,(hb t ht ht1 x y hy).2⟩
    exact (hι x _).trans ((mul_le_mul_of_nonneg_left hs hCι).trans_eq (by ring))
  have hCp : 0 ≤ Cι*C*t^p := by positivity
  have hb0 (b : EuclideanSpace ℝ (Fin W.n) [⋀^Fin 0]→L[ℝ] ℝ) : ‖b ![]‖ ≤ ‖b‖ := by
    simpa using b.le_opNorm ![]
  constructor
  · apply ContinuousLinearMap.opNorm_le_bound _ hCp
    intro b
    rw [zeroFormHeatCutoffResidualKernel_apply g W o χ ht]
    dsimp only
    rw [zeroCutoff_smul χ (b ![]),map_smul (metricHodgeLaplacianZeroForm g o) (b ![]),
      map_smul (metricHodgeLaplacianZeroForm g o) (b ![]),zeroCutoff_smul χ (b ![]),← smul_sub]
    change ‖W.ι 0 x ((b ![] • R) x)‖ ≤ _
    calc
      _ = ‖b ![] • W.ι 0 x (R x)‖ := congrArg norm ((W.ι 0 x).map_smul (b ![]) (R x))
      _ ≤ ‖b ![]‖ * ‖W.ι 0 x (R x)‖ := (norm_smul (b ![]) (W.ι 0 x (R x))).le
      _ ≤ ‖b‖ * (Cι*C*t^p) := mul_le_mul (hb0 b) hR (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _
  · apply ContinuousLinearMap.opNorm_le_bound _ hCp
    intro b
    rw [zeroFormHeatCutoffResidualLaplacianKernel_apply g W o χ ht]
    dsimp only
    rw [zeroCutoff_smul χ (b ![]),map_smul (metricHodgeLaplacianZeroForm g o) (b ![]),
      map_smul (metricHodgeLaplacianZeroForm g o) (b ![]),zeroCutoff_smul χ (b ![]),← smul_sub,
      map_smul (metricHodgeLaplacianZeroForm g o) (b ![])]
    change ‖W.ι 0 x ((b ![] • metricHodgeLaplacianZeroForm g o R) x)‖ ≤ _
    calc
      _ = ‖b ![] • W.ι 0 x (metricHodgeLaplacianZeroForm g o R x)‖ :=
        congrArg norm ((W.ι 0 x).map_smul (b ![]) (metricHodgeLaplacianZeroForm g o R x))
      _ ≤ ‖b ![]‖ * ‖W.ι 0 x (metricHodgeLaplacianZeroForm g o R x)‖ := (norm_smul (b ![]) (W.ι 0 x (metricHodgeLaplacianZeroForm g o R x))).le
      _ ≤ ‖b‖ * (Cι*C*t^p) := mul_le_mul (hb0 b) hRL (norm_nonneg _) (norm_nonneg _)
      _ = _ := mul_comm _ _

end IndexTheory.Analysis
