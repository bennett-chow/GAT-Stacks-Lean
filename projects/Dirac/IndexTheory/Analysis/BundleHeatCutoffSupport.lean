import IndexTheory.Connection.ConnectionLaplacianVanishing

/-! # A bundle heat residual vanishes away from its cutoff support -/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Analysis.HeatEquation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- Cutting off an arbitrary time-dependent section makes its heat residual
vanish outside the cutoff support. Its extension outside the chart requires
no differentiability assumptions. -/
theorem cutoffSection_heat_residual_eq_zero_of_notMem_tsupport
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ y, V y →L[ℝ] V y) (u : ℝ → ∀ y, V y)
    {χ : M → ℝ} {q : M} (hq : q ∉ tsupport χ) (t : ℝ) :
    deriv (fun s => χ q • u s q) t -
      (rawBundleConnLap g cov (fun y => χ y • u t y) q - K q (χ q • u t q)) = 0 := by
  have hχ : χ =ᶠ[𝓝 q] fun _ => 0 := notMem_tsupport_iff_eventuallyEq.mp hq
  have hz : ∀ᶠ y in 𝓝 q, χ y • u t y = 0 := by
    filter_upwards [hχ] with y hy
    simp only [hy, zero_smul]
  rw [rawBundleConnLap_eq_zero_of_eventuallyEq_zero g cov hz]
  simp only [hχ.eq_of_nhds, zero_smul, map_zero, sub_zero, deriv_const]

end DifferentialGeometry.Analysis.HeatEquation
