import SpinCIndex.evidence.ProBundleSupportConsumer
import IndexTheory.Connection.ConnectionLaplacianVanishing
import Mathlib.Topology.Algebra.Support

/-! Locality preserves the actual closed support through every finite power
of the connection Laplacian minus potential. The section can have an arbitrary
extension outside the original chart. No global section regularity is needed
to conclude vanishing where its germ is zero. -/

noncomputable section
open Bundle Manifold Filter DifferentialGeometry Set
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff Topology
open IndexTheory.SpinCIndex.ProBundleSupportConsumer
namespace IndexTheory.SpinCIndex.ProWeightedBundleSupportConsumer

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [TopologicalSpace P]

/-- Arbitrary scalar weights cannot enlarge the original amplitude's joint
closed support, even after every finite raw spatial iterate. In particular,
the Gaussian may use an arbitrary exterior phase extension. -/
theorem iterate_weighted_bundleOperator_norm_tsupport_subset
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ y, V y →L[ℝ] V y) (σ : P → ∀ y, V y)
    (w : P → M → ℝ) (j : ℕ) :
    let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
    tsupport (fun z : P × M =>
      ‖((L^[j]) (fun y => w z.1 y • σ z.1 y)) z.2‖) ⊆
        tsupport (fun z : P × M => ‖σ z.1 z.2‖) := by
  apply (iterate_bundleOperator_norm_tsupport_subset g cov K
    (fun p y => w p y • σ p y) j).trans
  apply closure_minimal ?_ (isClosed_tsupport (fun z : P × M => ‖σ z.1 z.2‖))
  intro z hz
  by_contra hout
  have hzero : ‖σ z.1 z.2‖ = 0 := image_eq_zero_of_notMem_tsupport (f := fun z : P × M => ‖σ z.1 z.2‖) hout
  apply hz
  change ‖w z.1 z.2 • σ z.1 z.2‖ = 0
  rw [norm_eq_zero.mp hzero, smul_zero, norm_zero]

#check @iterate_weighted_bundleOperator_norm_tsupport_subset
#print axioms iterate_weighted_bundleOperator_norm_tsupport_subset

end IndexTheory.SpinCIndex.ProWeightedBundleSupportConsumer
