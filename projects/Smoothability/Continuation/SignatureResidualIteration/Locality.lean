import Continuation.SignatureGaussianIteration.Linearity
import Continuation.SignatureCoefficientAgreement.Locality

/-! Locality of finite powers of a connection Laplacian with potential. -/
noncomputable section
open Bundle Set Filter DifferentialGeometry
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]

private local instance : IsManifold I 1 M := IsManifold.of_le (by norm_num : (1 : WithTop ℕ∞) ≤ ∞)

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  DifferentialGeometry.Tensor0SBundle.tangentSpaceNormedSpace x


variable (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
  [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
  (K : ∀ x, V x →L[ℝ] V x)
  (hK : ContMDiff I (I.prod 𝓘(ℝ, F →L[ℝ] F)) ∞
    (fun x => (⟨x, K x⟩ : TotalSpace (F →L[ℝ] F) (fun y => V y →L[ℝ] V y))))
include hK

/-- On an open set, every finite heat-operator power depends only on the original
smooth section germ. Regularity of the second section follows from its local equality. -/
theorem bundleLaplacian_sub_potential_iterate_congr_of_eqOn
    {U : Set M} (hU : IsOpen U) {ψ φ : ∀ x, V x}
    (hψ : ContMDiffOn I (I.prod 𝓘(ℝ, F)) ∞
      (fun x => TotalSpace.mk' F x (ψ x)) U)
    (hψφ : ∀ x ∈ U, ψ x = φ x) (j : ℕ) {q : M} (hq : q ∈ U) :
    let L := fun σ x => rawBundleConnLap g cov σ x -
      K x (σ x)
    ((L^[j]) ψ) q = ((L^[j]) φ) q := by
  let L := fun σ x => rawBundleConnLap g cov σ x -
    K x (σ x)
  have hLs := contMDiffOn_iterate_bundleLaplacian_sub_potential g cov K hK hU hψ
  change ((L^[j]) ψ) q = ((L^[j]) φ) q
  induction j generalizing q with
  | zero => exact hψφ q hq
  | succ j ih =>
    have heq : ∀ᶠ x in 𝓝 q, ((L^[j]) ψ) x = ((L^[j]) φ) x := by
      filter_upwards [hU.mem_nhds hq] with x hx
      exact ih hx
    have hraw := rawBundleConnLap_congr_of_eventuallyEq g cov hc
      (((hLs j).contMDiffAt (hU.mem_nhds hq)).of_le (by simp)) heq
    simpa only [Function.iterate_succ_apply', L] using! congrArg₂
      (fun a b : V q => a - K q b) hraw (ih hq)


end DifferentialGeometry.Geometry.Connection
