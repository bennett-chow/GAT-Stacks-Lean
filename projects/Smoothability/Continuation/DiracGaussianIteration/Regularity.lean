import Continuation.DiracGaussianIteration.Conjugation
import Continuation.DiracPartialConnection.PartialLaplacian
import Continuation.DiracComplexCurvature.OriginalComplex

/-! Joint smoothness of the original heat operator and its polynomial Gaussian rescaling. -/

noncomputable section

open Bundle Set
open DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace Smoothability.SpinSpinCCompatibility

local notation "E4" => EuclideanSpace ℝ (Fin 4)
local notation "S" => Fin 4 → ℂ

variable {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E4 H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private local instance gaussianSpinorNorm (x : M) : NormedAddCommGroup (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedAddCommGroup S)
private local instance gaussianSpinorSpace (x : M) : NormedSpace ℝ (s.spinorCore.Fiber x) :=
  inferInstanceAs (NormedSpace ℝ S)
private local instance gaussianSpinorBundle : FiberBundle S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas
private local instance gaussianSpinorVector : VectorBundle ℝ S s.spinorCore.Fiber :=
  s.spinorSmoothAtlas_realVectorBundle
private local instance gaussianSpinorSmooth : ContMDiffVectorBundle ∞ S s.spinorCore.Fiber I :=
  s.spinorSmoothAtlas_contMDiffVectorBundle

variable {EP : Type*} [NormedAddCommGroup EP] [NormedSpace ℝ EP]
  {HP : Type*} [TopologicalSpace HP] {IP : ModelWithCorners ℝ EP HP}
  {P : Type*} [TopologicalSpace P] [ChartedSpace HP P] [IsManifold IP 1 P]

/-- The literal original raw-minus-curvature heat operator preserves joint smoothness.
Regularity of its coefficients follows from the original tangent Spin lift. -/
theorem contMDiffOn_originalHeatOperator_partial
    {U : Set (P × M)} (hU : IsOpen U) {σ : P → ∀ x, s.spinorCore.Fiber x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (σ z.1 z.2)) U) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2
        (rawBundleConnLap s.metric s.spinConnection (σ z.1) z.2 -
          s.spinCurvatureEndomorphism z.2 (σ z.1 z.2))) U := by
  have hraw := contMDiffOn_originalRawConnectionLaplacian_partial s hU hσ
  have hpot := (s.contMDiff_spinCurvatureEndomorphism.comp contMDiff_snd).contMDiffOn
    |>.clm_bundle_apply hσ
  have hneg := (contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hpot
  simpa only [neg_one_smul, sub_eq_add_neg] using hraw.add_bundle hneg

/-- The polynomial eikonal Gaussian operator is jointly smooth even at time zero.
The phase, time and section are smooth on the same open parameter domain. -/
theorem contMDiffOn_originalEikonalGaussianConnLap_partial
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {σ : P → ∀ x, s.spinorCore.Fiber x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (σ z.1 z.2)) U) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2
        (eikonalGaussianConnLap s.metric s.spinConnection s.spinCurvatureEndomorphism
          (e z.1) (τ z.1) (σ z.1) z.2)) U := by
  have hraw := contMDiffOn_originalRawConnectionLaplacian_partial s hU hσ
  have hL := contMDiffOn_originalHeatOperator_partial s hU hσ
  have heraw := contMDiffOn_originalRawConnectionLaplacian_partial s hU
    (ψ := fun p x => e p x • σ p x) (he.smul_totalSpace hσ)
  have h1 := (hτ.pow 2).smul_totalSpace hL
  have h2 := (hτ.neg.div_const 2).smul_totalSpace heraw
  have h3 := ((hτ.mul he).div_const 2).smul_totalSpace hraw
  have h4 := (he.div_const 2).smul_totalSpace hσ
  simpa only [eikonalGaussianConnLap, Pi.mul_apply, Function.uncurry,
    neg_div, neg_smul, sub_eq_add_neg] using! ((h1.add_bundle h2).add_bundle h3).add_bundle h4

/-- All finite iterates of the same polynomial Gaussian operator remain jointly smooth,
including parameters whose time value is zero. -/
theorem contMDiffOn_iterate_originalEikonalGaussianConnLap_partial
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {σ : P → ∀ x, s.spinorCore.Fiber x}
    (hσ : ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (σ z.1 z.2)) U) (j : ℕ) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2
        (((eikonalGaussianConnLap s.metric s.spinConnection s.spinCurvatureEndomorphism
          (e z.1) (τ z.1))^[j]) (σ z.1) z.2)) U := by
  induction j with
  | zero => exact hσ
  | succ j ih =>
    simpa only [Function.iterate_succ_apply'] using!
      contMDiffOn_originalEikonalGaussianConnLap_partial s hU he hτ
        (σ := fun p => ((eikonalGaussianConnLap s.metric s.spinConnection
          s.spinCurvatureEndomorphism (e p) (τ p))^[j]) (σ p)) ih

end Smoothability.SpinSpinCCompatibility
