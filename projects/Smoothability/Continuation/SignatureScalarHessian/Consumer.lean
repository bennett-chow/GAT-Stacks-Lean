import Continuation.SignatureScalarHessian.All
/-! Consumers of the original scalar Hessian and its exact comparisons. -/
noncomputable section
open Bundle Manifold Set Filter
open scoped Manifold ContDiff Topology
open DifferentialGeometry DifferentialGeometry.Geometry.Connection
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

-- The raw Hessian retains the original nondifferentiable branch.
example (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M)
    (hf : ¬MDiffAtCotangent (mvfderiv I f) x) : abstractHessian g f x = 0 :=
  cotangentCovAt_of_not_diff (LeviCivita g) hf

-- Original cotangent pairing identifies the actual correction, with no metric assumption.
example (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    {θ : ∀ x, TangentSpace I x →L[ℝ] ℝ} {Y : ∀ x, TangentSpace I x} {x : M}
    (hθ : MDiffAtCotangent θ x) (hY : MDiffAt (T% Y) x) (v : TangentSpace I x) :
    cotangentCov cov θ x v (Y x) =
      mvfderiv I (fun y => θ y (Y y)) x v - θ x (cov Y x v) :=
  (eq_sub_of_add_eq (cotangentCov_dualPairing cov hθ hY v).symm)

-- No differentiability of the curve or time-dependent scalar is needed for this raw identity.
example (γ : ℝ → M) (z : ℝ → ℝ) (J : Set ℝ) (t : ℝ) :
    (CovariantDerivative.trivial I M ℝ).derivAlongWithin γ z J t = derivWithin z J t :=
  CovariantDerivative.derivAlongWithin_trivial γ z J t

-- Values away from a neighborhood may be changed arbitrarily.
example (g : SmoothRiemannianMetric I M) (f h : M → ℝ) (x : M)
    {U : Set M} [DecidablePred (· ∈ U)] (hU : U ∈ 𝓝 x) :
    abstractHessian g (fun y => if y ∈ U then f y else h y) x = abstractHessian g f x := by
  classical
  apply abstractHessian_congr_of_eventuallyEq
  filter_upwards [hU] with y hy
  exact ite_eq_left hy

-- Symmetry gives the genuine quadratic polarization identity.
example [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (v w : TangentSpace I x) :
    abstractHessian g f x (v + w) (v + w) =
      abstractHessian g f x v v + 2 * abstractHessian g f x v w +
        abstractHessian g f x w w := by
  simp only [map_add, add_apply]
  rw [abstractHessian_symm g hf w v]
  ring

-- At a critical point, acceleration drops out even for a nongeodesic curve.
example [T2Space M] (g : SmoothRiemannianMetric I M) {f : M → ℝ}
    {γ : ℝ → M} {t : ℝ} (hf : ContMDiffAt I 𝓘(ℝ) 2 f (γ t))
    (hγ : ContMDiffAt 𝓘(ℝ) I 2 γ t) (hcritical : mvfderiv I f (γ t) = 0) :
    iteratedDeriv 2 (f ∘ γ) t =
      abstractHessian g f (γ t)
        (mfderiv 𝓘(ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1))
        (mfderiv 𝓘(ℝ) I γ t ((NormedSpace.fromTangentSpace t).symm 1)) := by
  have h := iteratedDeriv_two_eq_abstractHessian_add g hf hγ
  dsimp only at h
  simpa only [hcritical, zero_apply, add_zero] using h

-- The zero-dimensional case does not acquire a positive-rank premise.
example [Subsingleton E] (g : SmoothRiemannianMetric I M) (f : M → ℝ) (x : M) :
    abstractHessian g f x = 0 := by
  ext v w
  have hv : (v : E) = (0 : E) := @Subsingleton.elim E _ v 0
  change v = 0 at hv
  simp only [hv, map_zero, zero_apply]

-- The existing actual Hom Hessian inherits symmetry through the proved comparison.
example [T2Space M] [BoundarylessManifold I M] (g : SmoothRiemannianMetric I M)
    {f : M → ℝ} {x : M} (hf : ContMDiffAt I 𝓘(ℝ) 2 f x) (v w : TangentSpace I x) :
    (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g) f x v w =
      (CovariantDerivative.trivial I M ℝ).hessian (LeviCivita g) f x w v := by
  rw [CovariantDerivative.hessian_trivial_eq_cotangentCov _ hf]
  exact abstractHessian_symm g hf v w
