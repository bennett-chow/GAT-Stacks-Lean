import DifferentialGeometry.Geometry.Metric.TensorInner.FiberNorm.Norm
import IndexTheory.Analysis.HeatKernelParametrixBounds
import IndexTheory.Analysis.ScalarHeatColumnSobolevBound
import IndexTheory.Analysis.TensorSobolevJetInterpolation
import IndexTheory.Analysis.ScalarTensorSobolevMultiplication
import DifferentialGeometry.Analysis.Spectral.Tensor.CovGrad.Iterated.Locality
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linter

/-! # Arbitrary polynomial decay of actual heat-kernel jets off the diagonal -/
noncomputable section
open Bundle Manifold Set Filter Topology MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Riemannian DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorMetric DifferentialGeometry.Integral.L2
open DifferentialGeometry.Analysis.Spectral DifferentialGeometry.Analysis.Sobolev
open DifferentialGeometry.Analysis.Parabolic.TensorHeatEquation
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open DifferentialGeometry.Analysis.HeatEquation DifferentialGeometry.Analysis.Laplacian
open scoped Manifold ContDiff
namespace IndexTheory.Analysis

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {M : Type*} [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]
  [T2Space M] [CompactSpace M] [T2Space (TangentBundle 𝓘(ℝ, E) M)]
attribute [-instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace 𝓘(ℝ, E) x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold 𝓘(ℝ, E) M] [CompleteSpace M]
private abbrev scalarJetTangentContinuity :=
  IsContinuousRiemannianBundle E (fun x : M => TangentSpace 𝓘(ℝ, E) x)
variable [scalarJetTangentContinuity (E := E) (M := M)]
attribute [local instance] DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace

/-- On any two disjoint closed sets, all spatial covariant derivatives of the actual
heat kernel decay faster than any prescribed nonnegative integer power of time.
The bound is uniform in both base points. -/
theorem exists_scalarHeatKernelColumn_covariantDerivative_offDiagonal_bound
    (g : SmoothRiemannianMetric 𝓘(ℝ, E) M) (hEnorm : IsMetricNorm g)
    (o : ManifoldOrientation 𝓘(ℝ, E) M 4) (W : Whitney.Data E M)
    {A B : Set M} (hA : IsClosed A) (hB : IsClosed B) (hAB : Disjoint A B)
    (j p : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ) (ht : 0 < t), t ≤ 1 →
      ∀ x ∈ A, ∀ y ∈ B,
        riemannianFiberNormSq g 0 (0 + j) x
          ((iteratedCovGrad g 0 0 j (scalarCcLift g (scalarHeatKernelColumn g t ht y))).toSection x) ≤
          (C * t ^ p) ^ 2 := by
  obtain ⟨χ, hχ0, hχ1, hχ⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed
    𝓘(ℝ, E) (n := (⊤ : ℕ∞)) hB hA hAB.symm
  let O : Set (M × M) := (B ×ˢ tsupport χ)ᶜ
  have hO : IsOpen O := (hB.prod (isClosed_tsupport χ)).isOpen_compl
  have hdiag (x : M) : (x, x) ∈ O := by
    intro hx
    have hzero : ∀ᶠ z in 𝓝 x, χ z = 0 := hχ0.filter_mono (nhds_le_nhdsSet hx.1)
    exact (notMem_tsupport_iff_eventuallyEq.mpr hzero) hx.2
  let n := 3 + j
  let rate := 2 * p + j + 2
  obtain ⟨G, R, -, -, C₀, hC₀, -, hsmall⟩ :=
    exists_zeroForm_heatKernel_parametrix_bounds_pow g hEnorm o W O hO hdiag
      (rate + 6) rate le_rfl (by rw [o.dimension_eq]; norm_num)
  obtain ⟨C₁, hC₁, hjet⟩ := exists_covariantDerivative_le_uniform_mul_sobolev g 0 j
  obtain ⟨C₂, hC₂, hχmul⟩ := exists_scalarSmul_sobolev_bound g 0 (2 * n) χ
  obtain ⟨C₃, hC₃, hheat⟩ := exists_scalarHeatKernelColumn_sobolev_smallTime_bound g o n
  let C := C₁ * C₀ * C₂ * C₃
  have hC : 0 ≤ C := by dsimp [C]; positivity
  refine ⟨Real.sqrt C, Real.sqrt_nonneg _, fun t ht ht1 x hx y hy => ?_⟩
  let S := scalarCcLift g (scalarHeatKernelColumn g t ht y)
  let Sχ := scalarSmul g 0 0 χ S
  have hχlow : ∀ z : M, riemannianFiberNormSq g 0 0 z (Sχ.toSection z) ≤
      (C₀ * t ^ (rate + 3)) ^ 2 := by
    intro z
    rw [show Sχ.toSection z = χ z • S.toSection z from scalarSmul_toSection_apply g 0 0 χ S z,
      riemannianFiberNormSq_smul]
    by_cases hz : z ∈ tsupport χ
    · have hs := hsmall t ⟨ht, ht1⟩ z y (by simpa only [O, mem_compl_iff, not_not, Set.mem_prod] using And.intro hy hz)
      have hc : χ z ^ 2 ≤ 1 := by nlinarith [(hχ z).1, (hχ z).2]
      rw [riemannianFiberNormSq_scalarCcLift]
      have hsq : (heatKernel g t z y) ^ 2 ≤ (C₀ * t ^ (rate + 3)) ^ 2 := by
        simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (by positivity)).mpr hs
      simpa only [sq_abs, scalarHeatKernelColumn] using
        (mul_le_of_le_one_left (sq_nonneg (heatKernel g t z y)) hc).trans hsq
    · rw [image_eq_zero_of_notMem_tsupport hz, zero_pow (by decide), zero_mul]
      positivity
  have hhigh : ‖ccTensorToHs g 0 ((2 * n : ℕ) : ℝ) Sχ‖ ≤
      C₂ * (C₃ / t ^ (n + 2)) :=
    (hχmul S).trans (mul_le_mul_of_nonneg_left (hheat t ht ht1 y) hC₂)
  have hpoint := hjet Sχ (C₀ * t ^ (rate + 3)) (by positivity) hχlow x
  rw [o.dimension_eq] at hpoint
  change _ ≤ C₁ * (C₀ * t ^ (rate + 3)) *
    ‖ccTensorToHs g 0 ((2 * n : ℕ) : ℝ) Sχ‖ at hpoint
  have heq : (iteratedCovGrad g 0 0 j Sχ).toSection x =
      (iteratedCovGrad g 0 0 j S).toSection x := by
    apply iteratedCovGrad_toSection_apply_congr_of_eventuallyEq g 0 0
    filter_upwards [hχ1.filter_mono (nhds_le_nhdsSet hx)] with z hz
    rw [scalarSmul_toSection_apply, hz, one_smul]
  rw [heq] at hpoint
  refine (hpoint.trans (mul_le_mul_of_nonneg_left hhigh (by positivity))).trans_eq ?_
  have hp : rate + 3 = 2 * p + (n + 2) := by dsimp [rate, n]; omega
  rw [hp, pow_add, mul_pow, Real.sq_sqrt hC, ← pow_mul]
  dsimp [C]
  field_simp
  ring

end IndexTheory.Analysis
