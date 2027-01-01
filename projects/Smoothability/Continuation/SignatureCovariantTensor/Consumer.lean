import Continuation.SignatureCovariantTensor.All
import Continuation.SignatureCurvatureAction.All

/-! Consumers of the original derivative, its regularity and exact evaluation. -/

noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.TensorLieDeriv DifferentialGeometry.PDE.RicciFlow
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff BigOperators

section General
variable {𝕜 : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] [FiniteDimensional 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (s : ℕ) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (α : Tensor0SField ∞ s (I := I) (M := M)) :
    TotalNabla0SRegular s cov α := totalNabla0S_regularity s cov hcov α

example (s : ℕ) (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α β : Tensor0SField ∞ s (I := I) (M := M)) (c : 𝕜) (x : M) :
    totalNabla0SFun s cov (α + c • β) x =
      totalNabla0SFun s cov α x + c • totalNabla0SFun s cov β x := by
  rw [totalNabla0SFun_add, totalNabla0SFun_smul]

example (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (α : Tensor0SField ∞ 1 (I := I) (M := M)) (Y : (p : M) → TangentSpace I p)
    {x : M} (hY : MDifferentiableAt I I.tangent (T% Y) x) (X : TangentSpace I x) :
    totalNabla0SFun 1 cov α x (Fin.cons X (fun _ => Y x)) =
      mvfderiv I (fun p => α p (fun _ => Y p)) x X -
        α x (fun _ => cov Y x X) := by
  rw [totalNabla0SFun_apply_differentiable_slots 1 cov α (fun _ => Y) (fun _ => hY)]
  simp only [Fin.sum_univ_one]
  congr 2
  funext a
  have ha : a = 0 := Subsingleton.elim _ _
  subst a
  exact Function.update_self 0 _ _
end General

section Metric
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

example (s : ℕ) (g : SmoothRiemannianMetric I M)
    (α : Tensor0SField ∞ s (I := I) (M := M)) :
    ContMDiff I (I.prod 𝓘(ℝ, Tensor0SModel (s + 2) ℝ E)) ∞
      (fun x => TotalSpace.mk' (Tensor0SModel (s + 2) ℝ E) x
        (metricNabla0S g (metricNabla0S g α) x)) :=
  (metricNabla0S g (metricNabla0S g α)).contMDiff

private theorem metric_scalar (g : SmoothRiemannianMetric I M)
    (f : M → ℝ) (hf : ContMDiff I 𝓘(ℝ) ∞ f) (x : M) (X : TangentSpace I x) :
    metricNabla0S g (Tensor0SField.fromScalarField ∞ f hf) x (Fin.cons X Fin.elim0) =
      mvfderiv I f x X := by
  rw [metricNabla0S_apply]
  have h := totalNabla0SFun_apply_differentiable_slots 0 (metricCov g)
    (Tensor0SField.fromScalarField ∞ f hf)
    (fun (a : Fin 0) (_ : M) => Fin.elim0 a) (fun a => Fin.elim0 a) X
  simpa only [Finset.univ_eq_empty, Finset.sum_empty, sub_zero,
    Tensor0SField.fromScalarField_apply] using h
end Metric

example (g : SmoothRiemannianMetric 𝓘(ℝ, ℝ) ℝ) (x X : ℝ) :
    metricNabla0S g (Tensor0SField.fromScalarField ∞ (fun t : ℝ => t * t)
      (contMDiff_id.mul contMDiff_id)) x
      (Fin.cons (show TangentSpace 𝓘(ℝ, ℝ) x from X) Fin.elim0) = 2 * x * X := by
  rw [metric_scalar, mvfderiv_eq_fderiv]
  change fderiv ℝ (fun t : ℝ => t * t) x X = _
  have hd := (hasDerivAt_id x).mul (hasDerivAt_id x)
  change fderiv ℝ (id * id) x X = _
  rw [hd.hasFDerivAt.fderiv]
  change X * (1 * x + x * 1) = _
  ring
