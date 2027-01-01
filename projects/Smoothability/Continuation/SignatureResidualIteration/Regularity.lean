import Continuation.DiracResidualPolynomial.Residual
import Continuation.SignatureGaussianIteration.Regularity

/-! Joint regularity through time zero of the original rescaled Gaussian residual. -/
noncomputable section
open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff
open DifferentialGeometry.Geometry.Connection
namespace DifferentialGeometry.Analysis.HeatEquation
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

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

/-- The rescaled residual coefficient for the given connection heat operator is jointly
smooth, including time zero, for every finite expansion order. The phase, time and original
coefficient sections need only be smooth on the same open parameter domain. -/
theorem contMDiffOn_bundleGaussianResidualCoefficient_partial
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {a : ℕ → P → ∀ x, V x} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F z.2 (a k z.1 z.2)) U) (d : ℝ) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F z.2
        (DifferentialGeometry.Analysis.HeatEquation.bundleGaussianResidualCoefficient
          g cov K d (e z.1)
          (fun k => a k z.1) N (τ z.1) z.2)) U := by
  have hS := (contMDiff_snd.contMDiffOn (s := U)).sum_bundle
    (V := V) (F := F) (Finset.range (N + 1))
    (fun k hk => (hτ.pow k).smul_totalSpace
      (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  have hT := (contMDiff_snd.contMDiffOn (s := U)).sum_bundle
    (V := V) (F := F) (Finset.range (N + 1))
    (fun k hk => ((contMDiffOn_const (c := (k : ℝ))).mul (hτ.pow (k - 1))).smul_totalSpace
      (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  have hB := contMDiffOn_eikonalGaussianConnLap_partial g cov K hK hU he hτ
    (σ := fun p y => ∑ k ∈ Finset.range (N + 1), τ p ^ k • a k p y) hS
  have hscal := (he.div_const 2).sub ((contMDiffOn_const (c := d / 2)).mul hτ)
  have h1 := hscal.smul_totalSpace hS
  have h2 := (hτ.pow 2).smul_totalSpace hT
  have h3 := (contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hB
  simpa only [DifferentialGeometry.Analysis.HeatEquation.bundleGaussianResidualCoefficient,
    neg_one_smul, sub_eq_add_neg, Function.uncurry] using! (h1.add_bundle h2).add_bundle h3


end DifferentialGeometry.Analysis.HeatEquation
