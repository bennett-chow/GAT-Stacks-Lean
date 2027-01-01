import Continuation.DiracLaplacianProduct.ScalarHessian
import TauCeti.Geometry.Manifold.Riemannian.Gradient.ChainRule
import TauCeti.Geometry.Manifold.MFDeriv.NormedSpace

/-! The exponential chain rule for the actual local Laplace–Beltrami operator. -/

noncomputable section
open Bundle Set Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- The local exponential chain rule uses the given metric and the sign Δ = div grad. -/
theorem laplaceBeltrami_exp_of_contMDiffAt {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    laplaceBeltrami I (fun y => Real.exp (f y)) x =
      Real.exp (f x) * (laplaceBeltrami I f x +
        inner ℝ (mgradient I f x) (mgradient I f x)) := by
  have hfD := hf.mdifferentiableAt (by norm_num)
  have hG := mdifferentiableAt_mgradient hf
  have hExp : MDifferentiableAt I 𝓘(ℝ) (fun y => Real.exp (f y)) x :=
    (Real.contDiff_exp (n := 1)).contMDiff.mdifferentiableAt one_ne_zero |>.comp x hfD
  have hright := hExp.smul_section hG
  have hnear : ∀ᶠ y in 𝓝 x, mgradient I (fun z => Real.exp (f z)) y =
      Real.exp (f y) • mgradient I f y := by
    have hfn := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hf.of_le (by norm_num))
    filter_upwards [hfn] with y hfy
    exact mgradient_comp_hasDerivAt (Real.hasDerivAt_exp (f y))
      (hfy.mdifferentiableAt one_ne_zero)
  have hleft := hright.congr_of_eventuallyEq
    (hnear.mono fun y hy => congrArg (TotalSpace.mk' E y) hy)
  have hcov := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq hleft hright Filter.univ_mem hnear
  have hdiv : divergence I (mgradient I (fun y => Real.exp (f y))) x =
      divergence I ((fun y => Real.exp (f y)) • mgradient I f) x := by
    unfold divergence
    rw [hcov]
  rw [laplaceBeltrami_def, hdiv, divergence_smul_function I _ _ x hExp hG]
  have hd := TauCeti.mvfderiv_comp_apply_of_differentiableAt
    (Real.differentiableAt_exp) hfD (mgradient I f x)
  rw [(Real.hasDerivAt_exp (f x)).hasFDerivAt.fderiv] at hd
  change mvfderiv I (fun y => Real.exp (f y)) x (mgradient I f x) =
    mvfderiv I f x (mgradient I f x) * Real.exp (f x) at hd
  rw [hd, ← inner_mgradient]
  rw [laplaceBeltrami_def]
  ring

end TauCeti.Manifold
