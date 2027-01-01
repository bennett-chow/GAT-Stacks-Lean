import Continuation.DiracLaplacianProduct.Product
import Continuation.DiracLaplacianProduct.ScalarExponential

/-! Exponential conjugation of the original raw connection Laplacian. -/

noncomputable section
open Bundle TauCeti.Manifold
open scoped Manifold ContDiff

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


/-- Exponential conjugation retains the original connection, metric and scalar operators. -/
theorem rawBundleConnLap_exp_smul
    (g : SmoothRiemannianMetric I M) (cov : CovariantDerivative I F V)
    [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {f : M → ℝ} {σ : ∀ y, V y} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x) :
    let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
    rawBundleConnLap g cov (fun y => Real.exp (f y) • σ y) x =
      Real.exp (f x) • (rawBundleConnLap g cov σ x +
        (2 : ℝ) • cov σ x (mgradient I f x) +
        (laplaceBeltrami I f x + inner ℝ (mgradient I f x) (mgradient I f x)) • σ x) := by
  let _ : RiemannianBundle (TangentSpace I : M → Type _) := ⟨g.toRiemannianMetric⟩
  dsimp only
  have hExp : ContMDiffAt I 𝓘(ℝ) 2 (fun y => Real.exp (f y)) x :=
    Real.contDiff_exp.contMDiff.contMDiffAt.comp x hf
  have hgrad : mgradient I (fun y => Real.exp (f y)) x =
      Real.exp (f x) • mgradient I f x := by
    simpa only [Function.comp_apply] using!
      mgradient_comp_hasDerivAt (Real.hasDerivAt_exp (f x))
        (hf.mdifferentiableAt (by norm_num))
  rw [rawBundleConnLap_smul g cov hExp hσ,
    laplaceBeltrami_exp_of_contMDiffAt hf, hgrad, map_smul]
  module

end DifferentialGeometry.Geometry.Connection
