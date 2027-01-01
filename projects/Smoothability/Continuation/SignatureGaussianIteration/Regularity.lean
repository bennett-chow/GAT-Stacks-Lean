import Continuation.DiracGaussianIteration.Conjugation
import Continuation.SignatureCoefficientAgreement.ParameterLaplacian

/-! Joint regularity of a smooth connection Laplacian with potential and its Gaussian rescaling. -/
noncomputable section
open Bundle Set DifferentialGeometry
open scoped Manifold ContDiff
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

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

/-- A smooth connection Laplacian minus a smooth potential preserves joint smoothness
on the common open parameter-and-point domain. -/
theorem contMDiffOn_bundleLaplacian_sub_potential_partial
    {U : Set (P × M)} (hU : IsOpen U) {σ : P → ∀ x, V x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F z.2 (σ z.1 z.2)) U) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F z.2
        (rawBundleConnLap g cov (σ z.1) z.2 -
          K z.2 (σ z.1 z.2))) U := by
  have hraw := contMDiffOn_rawBundleConnLap_partial g cov hc hU hσ
  have hpot := (hK.comp contMDiff_snd).contMDiffOn
    |>.clm_bundle_apply hσ
  have hneg := (contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hpot
  simpa only [neg_one_smul, sub_eq_add_neg] using hraw.add_bundle hneg

/-- The polynomial eikonal Gaussian operator is jointly smooth even at time zero.
The phase, time and section are smooth on the same open parameter domain. -/
theorem contMDiffOn_eikonalGaussianConnLap_partial
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {σ : P → ∀ x, V x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F z.2 (σ z.1 z.2)) U) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F z.2
        (eikonalGaussianConnLap g cov K
          (e z.1) (τ z.1) (σ z.1) z.2)) U := by
  have hraw := contMDiffOn_rawBundleConnLap_partial g cov hc hU hσ
  have hL := contMDiffOn_bundleLaplacian_sub_potential_partial g cov K hK hU hσ
  have heraw := contMDiffOn_rawBundleConnLap_partial g cov hc hU
    (σ := fun p x => e p x • σ p x) (he.smul_totalSpace hσ)
  have h1 := (hτ.pow 2).smul_totalSpace hL
  have h2 := (hτ.neg.div_const 2).smul_totalSpace heraw
  have h3 := ((hτ.mul he).div_const 2).smul_totalSpace hraw
  have h4 := (he.div_const 2).smul_totalSpace hσ
  simpa only [eikonalGaussianConnLap, Pi.mul_apply, Function.uncurry,
    neg_div, neg_smul, sub_eq_add_neg] using! ((h1.add_bundle h2).add_bundle h3).add_bundle h4

/-- All finite iterates of the same polynomial Gaussian operator remain jointly smooth,
including parameters whose time value is zero. -/
theorem contMDiffOn_iterate_eikonalGaussianConnLap_partial
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {σ : P → ∀ x, V x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F z.2 (σ z.1 z.2)) U) (j : ℕ) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, F)) ∞
      (fun z => TotalSpace.mk' F z.2
        (((eikonalGaussianConnLap g cov K
          (e z.1) (τ z.1))^[j]) (σ z.1) z.2)) U := by
  induction j with
  | zero => exact hσ
  | succ j ih =>
    simpa only [Function.iterate_succ_apply'] using!
      contMDiffOn_eikonalGaussianConnLap_partial g cov K hK hU he hτ
        (σ := fun p => ((eikonalGaussianConnLap g cov
          K (e p) (τ p))^[j]) (σ p)) ih

end DifferentialGeometry.Geometry.Connection
