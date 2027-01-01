import Continuation.DiracLaplacianProduct.FrameTrace
import Continuation.DiracLocalOperator.LocalDerivative
import Mathlib.Tactic.Module

/-! The scalar product rule for the original raw connection Laplacian. -/

noncomputable section
open Bundle Filter Set TauCeti.Manifold
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.Geometry.Connection

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

private theorem corrected_directional_product
    (cov : CovariantDerivative I F V)
    (hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞)
    {f : M → ℝ} {σ : ∀ y, V y} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (B : ∀ y, TangentSpace I y)
    (hB : ContMDiff I I.tangent ∞ (T% B)) (C : TangentSpace I x) :
    cov (fun y => cov (fun z => f z • σ z) y (B y)) x (B x) -
        cov (fun y => f y • σ y) x C =
      f x • (cov (fun y => cov σ y (B y)) x (B x) - cov σ x C) +
      (2 * mvfderiv I f x (B x)) • cov σ x (B x) +
      (mvfderiv I (fun y => mvfderiv I f y (B y)) x (B x) -
        mvfderiv I f x C) • σ x := by
  let β := fun y => cov σ y (B y)
  let dfB := fun y => mvfderiv I f y (B y)
  have hdfB : MDifferentiableAt I 𝓘(ℝ) dfB x := by
    obtain ⟨U, hU, hfU⟩ := (contMDiffAt_iff_contMDiffOn_nhds (by norm_num)).mp hf
    obtain ⟨W, hWU, hW, hxW⟩ := mem_nhds_iff.mp hU
    exact (((hfU.mono hWU).contMDiffOn_mvfderiv_apply hW
      (hB.of_le (by simp : (1 : ℕ∞ω) ≤ ∞)).contMDiffOn
      (by norm_num : (1 : ℕ∞ω) + 1 ≤ 2)).contMDiffAt (hW.mem_nhds hxW)).mdifferentiableAt
        one_ne_zero
  have hβ : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% β) x :=
    ((hc.contMDiffAt (m := 1) hσ (by norm_num)).clm_bundle_apply
      (hB.contMDiffAt.of_le (by simp))).mdifferentiableAt one_ne_zero
  have hfD := hf.mdifferentiableAt (by norm_num)
  have hσD := hσ.mdifferentiableAt (by norm_num)
  have hsum : MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% (f • β + dfB • σ)) x :=
    mdifferentiableAt_add_section (hfD.smul_section hβ) (hdfB.smul_section hσD)
  have hnear : ∀ᶠ y in 𝓝 x, cov (fun z => f z • σ z) y (B y) =
      f y • β y + dfB y • σ y := by
    have hfn := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hf.of_le (by norm_num))
    have hσn := (contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hσ.of_le (by norm_num))
    filter_upwards [hfn, hσn] with y hfy hσy
    exact congrArg (fun L : TangentSpace I y →L[ℝ] V y => L (B y))
      (cov.isCovariantDerivativeOnUniv.leibniz
        (hσy.mdifferentiableAt one_ne_zero) (hfy.mdifferentiableAt one_ne_zero))
  have hleft := hsum.congr_of_eventuallyEq
    (hnear.mono fun y hy => congrArg (TotalSpace.mk' F y) hy)
  have hD := cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq
    hleft hsum Filter.univ_mem hnear
  have hleib := cov.isCovariantDerivativeOnUniv.leibniz hσD hfD
  change cov (fun y => f y • σ y) x =
    f x • cov σ x + (mvfderiv I f x).smulRight (σ x) at hleib
  rw [hD, hleib, cov.isCovariantDerivativeOnUniv.add
    (hfD.smul_section hβ) (hdfB.smul_section hσD),
    cov.isCovariantDerivativeOnUniv.leibniz hβ hfD,
    cov.isCovariantDerivativeOnUniv.leibniz hσD hdfB]
  simp only [add_apply, smul_apply,
    ContinuousLinearMap.smulRight_apply, β, dfB]
  module

/-- Multiplying a C² section germ by a C² scalar gives both mixed derivatives,
with the actual gradient and Laplace–Beltrami operator of the original metric. -/
theorem rawBundleConnLap_smul
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [hc : CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {f : M → ℝ} {σ : ∀ y, V y} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    rawBundleConnLap g cov (fun y => f y • σ y) x =
      f x • rawBundleConnLap g cov σ x + (2 : ℝ) • cov σ x (mgradient I f x) +
        laplaceBeltrami I f x • σ x := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  classical
  rw [rawBundleConnLap_def, rawBundleConnLap_def,
    mgradient_eq_sum_smoothOrthoFrame g, laplaceBeltrami_eq_sum_smoothOrthoFrame g hf,
    map_sum, Finset.smul_sum, Finset.smul_sum, Finset.sum_smul,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  let _ : NeZero (Module.finrank ℝ E) := ⟨Nat.ne_of_gt (Nat.zero_lt_of_lt i.isLt)⟩
  simpa only [map_smul, smul_smul, Curvature.covApply] using!
    corrected_directional_product cov hc hf hσ
    (smoothOrthoFrame g x i) (smoothOrthoFrame_smooth g x i)
    (LeviCivita g (smoothOrthoFrame g x i) x (smoothOrthoFrame g x i x))

end DifferentialGeometry.Geometry.Connection
