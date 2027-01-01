import Continuation.DiracResidualPolynomial.Residual
import Continuation.DiracGaussianIteration.Regularity

/-! Joint regularity through time zero of the original rescaled residual coefficient. -/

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

/-- The rescaled residual coefficient for the original spinor heat operator is jointly
smooth, including time zero, for every finite expansion order. The phase, time and original
coefficient sections need only be smooth on the same open parameter domain. -/
theorem contMDiffOn_originalGaussianResidualCoefficient_partial
    {U : Set (P × M)} (hU : IsOpen U) {e : P → M → ℝ} {τ : P → ℝ}
    (he : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (Function.uncurry e) U)
    (hτ : ContMDiffOn (IP.prod I) 𝓘(ℝ, ℝ) ∞ (fun z => τ z.1) U)
    {a : ℕ → P → ∀ x, s.spinorCore.Fiber x} (N : ℕ)
    (ha : ∀ k ≤ N, ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2 (a k z.1 z.2)) U) (d : ℝ) :
    ContMDiffOn (IP.prod I) (I.prod 𝓘(ℝ, S)) ∞
      (fun z => TotalSpace.mk' S z.2
        (DifferentialGeometry.Analysis.HeatEquation.bundleGaussianResidualCoefficient
          s.metric s.spinConnection s.spinCurvatureEndomorphism d (e z.1)
          (fun k => a k z.1) N (τ z.1) z.2)) U := by
  have hS := (contMDiff_snd.contMDiffOn (s := U)).sum_bundle
    (V := s.spinorCore.Fiber) (F := S) (Finset.range (N + 1))
    (fun k hk => (hτ.pow k).smul_totalSpace
      (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  have hT := (contMDiff_snd.contMDiffOn (s := U)).sum_bundle
    (V := s.spinorCore.Fiber) (F := S) (Finset.range (N + 1))
    (fun k hk => ((contMDiffOn_const (c := (k : ℝ))).mul (hτ.pow (k - 1))).smul_totalSpace
      (ha k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))))
  have hB := contMDiffOn_originalEikonalGaussianConnLap_partial s hU he hτ
    (σ := fun p y => ∑ k ∈ Finset.range (N + 1), τ p ^ k • a k p y) hS
  have hscal := (he.div_const 2).sub ((contMDiffOn_const (c := d / 2)).mul hτ)
  have h1 := hscal.smul_totalSpace hS
  have h2 := (hτ.pow 2).smul_totalSpace hT
  have h3 := (contMDiffOn_const (c := (-1 : ℝ))).smul_totalSpace hB
  simpa only [DifferentialGeometry.Analysis.HeatEquation.bundleGaussianResidualCoefficient,
    neg_one_smul, sub_eq_add_neg, Function.uncurry] using! (h1.add_bundle h2).add_bundle h3

end Smoothability.SpinSpinCCompatibility
