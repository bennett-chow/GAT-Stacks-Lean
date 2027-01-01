import IndexTheory.Connection.ConnectionLaplacianLocality
import DifferentialGeometry.Geometry.Connection.Laplacian.VectorBundle

/-! # Vanishing of the connection Laplacian on a zero section germ -/
noncomputable section
open Bundle Manifold Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

/-- A section that vanishes in a neighborhood has zero connection Laplacian
there, without any global regularity assumption on its arbitrary extension. -/
theorem rawBundleConnLap_eq_zero_of_eventuallyEq_zero
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {σ : ∀ y, V y} {q : M} (hσ : ∀ᶠ y in 𝓝 q, σ y = 0) :
    rawBundleConnLap g cov σ q = 0 := by
  have hzero : rawBundleConnLap g cov (0 : ∀ y, V y) q = 0 :=
    rawBundleConnLap_eq_zero_of_eventually_zero g cov (0 : Cₛ^∞⟮I; F, V⟯)
      isOpen_univ (Set.mem_univ q) (fun _ _ => rfl)
  have hlocal := rawBundleConnLap_congr_of_eventuallyEq g cov hc
    (σ := (0 : ∀ y, V y)) (contMDiffAt_zeroSection ℝ V) (hσ.mono fun _ h => h.symm)
  exact hlocal.symm.trans hzero

end DifferentialGeometry.Geometry.Connection
