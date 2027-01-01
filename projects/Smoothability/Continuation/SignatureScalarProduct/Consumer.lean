import Continuation.SignatureScalarProduct.All

/-! Nonzero gradient and mixed-Hessian consumers, including zero-dimensional scalar trace. -/
noncomputable section
open Bundle DifferentialGeometry
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff

namespace SignatureScalarConsumer

private theorem scalar_identity_derivative (x X : ℝ) :
    mvfderiv 𝓘(ℝ) (fun t : ℝ => t) x X = X := by
  rw [mvfderiv_eq_fderiv]
  change fderiv ℝ id x X = X
  rw [fderiv_id]
  rfl

example (g : SmoothRiemannianMetric 𝓘(ℝ) ℝ) (x : ℝ) :
    0 < g.inner x (gradientFun g (fun t : ℝ => t) x)
      (gradientFun g (fun t : ℝ => t) x) := by
  apply g.pos
  intro hz
  have h := inner_gradientFun g (fun t : ℝ => t) x 1
  have h1 : mvfderiv 𝓘(ℝ) (fun t : ℝ => t) x
      (1 : TangentSpace 𝓘(ℝ) x) = 1 := scalar_identity_derivative x 1
  rw [hz, map_zero, zero_apply, h1] at h
  exact zero_ne_one h

example (base : CovariantDerivative 𝓘(ℝ) ℝ (TangentSpace 𝓘(ℝ) : ℝ → Type _)) :
    (CovariantDerivative.trivial 𝓘(ℝ) ℝ ℝ).hessian base
      (fun t : ℝ => t * t) 0 1 1 = 2 := by
  have hf : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) 2 (fun t : ℝ => t) 0 := contMDiffAt_id
  have hσ : ContMDiffAt 𝓘(ℝ) (𝓘(ℝ).prod 𝓘(ℝ)) 2
      (fun t : ℝ => (⟨t, t⟩ : TotalSpace ℝ (Bundle.Trivial ℝ ℝ))) 0 := by
    rw [contMDiffAt_section]
    exact hf
  have h := CovariantDerivative.hessian_smul (CovariantDerivative.trivial 𝓘(ℝ) ℝ ℝ)
    base hf hσ (1 : ℝ) (1 : ℝ)
  change (CovariantDerivative.trivial 𝓘(ℝ) ℝ ℝ).hessian base
    (fun t : ℝ => t * t) 0 1 1 = _ at h
  erw [zero_smul, CovariantDerivative.trivial_apply, scalar_identity_derivative] at h
  simpa only [zero_add, smul_eq_mul, mul_one, mul_zero, add_zero, one_add_one_eq_two] using h

section General
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

example (g : SmoothRiemannianMetric I M) (hdim : Module.finrank ℝ E = 0)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) :
    laplacian (LeviCivita g) g f x = 0 := by
  rw [← rawBundleConnLap_trivial_eq_laplacian g hf, rawBundleConnLap_def]
  exact Finset.sum_eq_zero (fun i _ => Fin.elim0 (hdim ▸ i))

example (g : SmoothRiemannianMetric I M)
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
    [∀ x, NormedAddCommGroup (V x)] [∀ x, NormedSpace ℝ (V x)]
    [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle ∞ F V I]
    (cov : CovariantDerivative I F V) [CovariantDerivative.ContMDiffCovariantDerivative cov ∞]
    {f : M → ℝ} {σ : ∀ y, V y} {x : M}
    (hf : ContMDiffAt I 𝓘(ℝ) 2 f x)
    (hσ : ContMDiffAt I (I.prod 𝓘(ℝ, F)) 2 (T% σ) x)
    (hfirst : cov σ x = 0) (hsecond : rawBundleConnLap g cov σ x = 0) :
    rawBundleConnLap g cov (fun y => f y • σ y) x =
      laplacian (LeviCivita g) g f x • σ x := by
  rw [rawBundleConnLap_smul_gradientFun g cov hf hσ, hfirst, hsecond,
    zero_apply, smul_zero, smul_zero, zero_add, zero_add]

end General
end SignatureScalarConsumer
