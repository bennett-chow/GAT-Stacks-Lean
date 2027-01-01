import Continuation.SignatureStarEndomorphism.FiniteHessian

/-! Germ invariance of the actual Hom-connection Hessian. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
namespace CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, AddCommGroup (V x)] [∀ x, Module ℝ (V x)]
  [∀ x, TopologicalSpace (V x)] [∀ x, IsTopologicalAddGroup (V x)]
  [∀ x, ContinuousSMul ℝ (V x)] [FiberBundle F V] [VectorBundle ℝ F V]
  [ContMDiffVectorBundle ∞ F V I]

/-- Agreement of twice differentiable section germs preserves the original Hessian. -/
theorem hessian_congr_of_eventuallyEq (cov : CovariantDerivative I F V)
    (hcov : cov.ContMDiffCovariantDerivative ∞)
    (base : CovariantDerivative I E (TangentSpace I : M → Type _))
    {σ τ : ∀ y, V y} {x : M}
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (hτ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% τ) x)
    (heq : ∀ᶠ y in 𝓝 x, σ y = τ y) :
    cov.hessian base σ x = cov.hessian base τ x := by
  have hDs := hcov.contMDiffAt (m := 1) hσ (by norm_num)
  have hDt := hcov.contMDiffAt (m := 1) hτ (by norm_num)
  have hsnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% σ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hσ.of_le (by norm_num))).mono (fun _ hy => hy.mdifferentiableAt (by simp))
  have htnear : ∀ᶠ y in 𝓝 x, MDifferentiableAt I (I.prod 𝓘(ℝ, F)) (T% τ) y :=
    ((contMDiffAt_iff_contMDiffAt_nhds (n := 1) (by simp)).mp
      (hτ.of_le (by norm_num))).mono (fun _ hy => hy.mdifferentiableAt (by simp))
  have hdeq : ∀ᶠ y in 𝓝 x, cov σ y = cov τ y := by
    filter_upwards [heq.eventually_nhds, hsnear, htnear] with y he hs ht
    exact cov.isCovariantDerivativeOnUniv.congr_of_eventuallyEq hs ht univ_mem he
  exact (DifferentialGeometry.HomConnectionGen.homBundleCovariantDerivativeGen
    I M E (TangentSpace I) F V base cov).isCovariantDerivativeOnUniv.congr_of_eventuallyEq
      (hDs.mdifferentiableAt (by simp)) (hDt.mdifferentiableAt (by simp)) univ_mem hdeq

end CovariantDerivative
