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
namespace IndexTheory.SpinCIndex.ProBundleSupportConsumer

variable {E H M F P : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
  [TopologicalSpace P]

/-- A zero spatial germ stays zero through every finite power of the SAME
raw connection Laplacian minus the original pointwise linear potential. -/
theorem iterate_bundleOperator_eventually_zero
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ y, V y →L[ℝ] V y) {σ : ∀ y, V y} {y : M}
    (hσ : ∀ᶠ x in 𝓝 y, σ x = 0) (j : ℕ) :
    let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
    ∀ᶠ x in 𝓝 y, ((L^[j]) σ) x = 0 := by
  let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
  change ∀ᶠ x in 𝓝 y, ((L^[j]) σ) x = 0
  induction j with
  | zero => exact hσ
  | succ j ih =>
    filter_upwards [eventually_eventually_nhds.mpr ih, ih] with x hx hx0
    rw [Function.iterate_succ_apply']
    change rawBundleConnLap g cov ((L^[j]) σ) x - K x (((L^[j]) σ) x) = 0
    rw [rawBundleConnLap_eq_zero_of_eventuallyEq_zero g cov hx, hx0, map_zero, sub_self]

/-- All finite generator iterates retain the JOINT closed support of the
original family. Norm support records zero in the varying ORIGINAL fiber. -/
theorem iterate_bundleOperator_norm_tsupport_subset
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    (K : ∀ y, V y →L[ℝ] V y) (σ : P → ∀ y, V y) (j : ℕ) :
    let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
    tsupport (fun z : P × M => ‖((L^[j]) (σ z.1)) z.2‖) ⊆
      tsupport (fun z : P × M => ‖σ z.1 z.2‖) := by
  let L := fun s x => rawBundleConnLap g cov s x - K x (s x)
  apply closure_minimal ?_ (isClosed_tsupport (fun z : P × M => ‖σ z.1 z.2‖))
  intro z hz
  by_contra h
  have hnorm : ∀ᶠ x in 𝓝 z.2, ‖σ z.1 x‖ = 0 :=
    (continuous_const.prodMk continuous_id).continuousAt.eventually
      (notMem_tsupport_iff_eventuallyEq.mp h)
  have hσ : ∀ᶠ x in 𝓝 z.2, σ z.1 x = 0 := hnorm.mono (fun _ hx => norm_eq_zero.mp hx)
  have he := iterate_bundleOperator_eventually_zero g cov K hσ j
  have hz0 : ((L^[j]) (σ z.1)) z.2 = 0 := he.self_of_nhds
  exact hz (norm_eq_zero.mpr hz0)

#check @iterate_bundleOperator_eventually_zero
#print axioms iterate_bundleOperator_eventually_zero
#check @iterate_bundleOperator_norm_tsupport_subset
#print axioms iterate_bundleOperator_norm_tsupport_subset

end IndexTheory.SpinCIndex.ProBundleSupportConsumer
