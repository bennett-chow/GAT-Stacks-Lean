import Continuation.DiracLaplacianProduct.ScalarExponential

/-! Scalar homogeneity of the actual Laplace–Beltrami operator on C² germs. -/
noncomputable section
open Bundle Filter
open scoped Manifold ContDiff Topology

namespace TauCeti.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 2 M]
  [RiemannianBundle (fun x : M => TangentSpace I x)]
  [IsContMDiffRiemannianBundle I 1 E (fun x : M => TangentSpace I x)]

/-- Constant multiplication commutes with the given scalar Laplacian on a C² germ. -/
theorem laplaceBeltrami_const_mul_of_contMDiffAt {f : M → ℝ} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (c : ℝ) :
    laplaceBeltrami I (fun y => c * f y) x = c * laplaceBeltrami I f x := by
  have hG := mdifferentiableAt_mgradient hf
  have hright := mdifferentiableAt_const.smul_section hG (f := fun _ : M => c)
  have hnear : ∀ᶠ y in 𝓝 x, mgradient I (fun z => c * f z) y =
      c • mgradient I f y := by
    have hfn := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hf.of_le (by norm_num))
    filter_upwards [hfn] with y hfy
    simpa only [mul_one, Function.comp_apply] using!
      mgradient_comp_hasDerivAt ((hasDerivAt_id (f y)).const_mul c)
        (hfy.mdifferentiableAt one_ne_zero)
  have hleft := hright.congr_of_eventuallyEq
    (hnear.mono fun y hy => congrArg (TotalSpace.mk' E y) hy)
  have hcov := (CovariantDerivative.leviCivitaConnection I M).isCovariantDerivativeOnUniv
    |>.congr_of_eventuallyEq hleft hright Filter.univ_mem hnear
  have hdiv : divergence I (mgradient I (fun y => c * f y)) x =
      divergence I (c • mgradient I f) x := by
    unfold divergence
    rw [hcov]
    rfl
  rw [laplaceBeltrami_def, hdiv, divergence_smul I c _ x hG, laplaceBeltrami_def]

end TauCeti.Manifold
