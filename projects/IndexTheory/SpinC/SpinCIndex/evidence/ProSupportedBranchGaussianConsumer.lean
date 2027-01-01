import IndexTheory.Analysis.BranchGaussianBanachApproximation

/-! Reuse the proved branch Gaussian approximate identity for already cutoff
coefficients. An auxiliary outer bump equals one on their ENTIRE support, so
it changes neither the coefficients nor the Gaussian polynomial. No regularity
of uncut arbitrary extensions or an extra canonical-chart overlap is assumed. -/
noncomputable section
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian
open DifferentialGeometry.Geometry.Riemannian.Exponential
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProSupportedBranchGaussianConsumer
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [NeZero (Module.finrank ℝ E)]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M] [T2Space (TangentBundle I M)]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
attribute [-instance] Tensor0SBundle.tangentSpaceNormedAddCommGroup
  Tensor0SBundle.tangentSpaceNormedSpace
variable [RiemannianBundle (fun x : M => TangentSpace I x)]
  [PseudoEMetricSpace M] [IsRiemannianManifold I M] [CompleteSpace M]
  [IsContinuousRiemannianBundle E (fun x : M => TangentSpace I x)]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The SAME Gaussian polynomial of continuous supported Banach coefficients
converges to its leading value at the original branch center. The support
controller is not multiplied into the integrand a second time. -/
theorem tendsto_integral_supported_branch_gaussian_polynomial
    {g : SmoothRiemannianMetric I M} {hEnorm : IsMetricNorm g} {p : M}
    (B : ExponentialInverseBranch g hEnorm p) (hB0 : (0 : E) ∈ B.hom.source)
    (N : ℕ) (χ : M → ℝ) (hc : HasCompactSupport χ) (hχp : χ p ≠ 0)
    (hsub : tsupport χ ⊆ B.dom) (a : ℕ → M → V)
    (ha : ∀ k ≤ N, Continuous (a k))
    (hzero : ∀ k ≤ N, ∀ y, χ y = 0 → a k y = 0) :
    Tendsto (fun s : ℝ => ∫ y,
      (((4 * Real.pi * s) ^ (-(Module.finrank ℝ E : ℝ) / 2)) *
        Real.exp (-branchEnergy g B y / (2 * s))) •
        ∑ k ∈ Finset.range (N + 1), s^k • a k y
      ∂riemannianVolumeMeasure I M g) (𝓝[>] 0) (𝓝 (a 0 p)) := by
  obtain ⟨ρ, hρ, hcρ, hρone, hsρ, _⟩ := DifferentialGeometry.Analysis.exists_mfd_bump
    (I := I) hc B.hom.open_target hsub
  have hp : p ∈ tsupport χ := subset_tsupport χ hχp
  have hρp : ρ p = 1 := hρone.self_of_nhdsSet hp
  have hρa (k : ℕ) (hk : k ≤ N) (y : M) : ρ y • a k y = a k y := by
    by_cases hy : χ y = 0
    · rw [hzero k hk y hy, smul_zero]
    · rw [show ρ y = 1 from hρone.self_of_nhdsSet (subset_tsupport χ hy), one_smul]
  have hlim := IndexTheory.Analysis.tendsto_integral_branch_gaussian_smul_polynomial_of_zero_mem
    B hB0 N ρ a hρ.continuous hcρ hρp hsρ ha
  apply hlim.congr'
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with y
  rw [mul_comm (ρ y), mul_smul, Finset.smul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro k hk
  rw [smul_comm, hρa k (Nat.le_of_lt_succ (Finset.mem_range.mp hk)) y]

#check @tendsto_integral_supported_branch_gaussian_polynomial
#print axioms tendsto_integral_supported_branch_gaussian_polynomial
end IndexTheory.SpinCIndex.ProSupportedBranchGaussianConsumer
