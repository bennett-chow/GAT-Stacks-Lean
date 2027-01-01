import Continuation.SignatureExteriorCovariant.CovariantFormula

/-! The original exterior derivative differentiated by the original metric connection. -/
noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.RSTensor
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff BigOperators
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem derivative_sum {ι : Type*} [Fintype ι] (f : ι → M → ℝ)
    {x : M} (X : TangentSpace I x)
    (hf : ∀ i, MDifferentiableAt I 𝓘(ℝ) (f i) x) :
    mvfderiv I (fun y => ∑ i, f i y) x X = ∑ i, mvfderiv I (f i) x X := by
  classical
  have h := (HasMFDerivAt.sum (t := Finset.univ) (fun i _ => (hf i).hasMFDerivAt)).mfderiv
  have heq : (fun y => ∑ i, f i y) = ∑ i, f i := by
    funext y
    exact (Finset.sum_apply y Finset.univ f).symm
  rw [heq]
  unfold mvfderiv
  rw [h]
  let d : ι → TangentSpace I x →L[ℝ] ℝ := fun i => by exact mfderiv I 𝓘(ℝ) (f i) x
  change (∑ i, d i) X = ∑ i, d i X
  exact _root_.sum_apply _ _ _

variable [T2Space M] [BoundarylessManifold I M]

/-- Covariantly differentiating the original exterior derivative alternates the form
slots of the actual second metric covariant derivative, in every positive degree. -/
theorem metricNabla0S_exteriorDerivative {n : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M (n + 1)) (x : M)
    (X : TangentSpace I x) (v : Fin (n + 2) → TangentSpace I x) :
    metricNabla0S g (AlternatingSection.toMultilinearSection (exteriorDerivative α)) x
        (Fin.cons X v) =
      ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
        metricNabla0S g (metricNabla0S g (AlternatingSection.toMultilinearSection α)) x
          (Fin.cons X (Fin.cons (v i) (i.removeNth v))) := by
  let A : Tensor0SField ∞ (n + 2) (I := I) (M := M) :=
    metricNabla0S g (AlternatingSection.toMultilinearSection α)
  let B : Tensor0SField ∞ (n + 2) (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection (exteriorDerivative α)
  change metricNabla0S g B x (Fin.cons X v) =
    ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
      metricNabla0S g A x (Fin.cons X (Fin.cons (v i) (i.removeNth v)))
  choose V hVx hVcov using fun i => TensorLieDeriv.exists_cov_zero_at (metricCov g) x (v i)
  let W : Fin (n + 2) → Fin (n + 2) →
      ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    fun i => Fin.cons (V i) (i.removeNth V)
  have hW (i : Fin (n + 2)) (y : M) : (fun a => W i a y) =
      Fin.cons (V i y) (i.removeNth (fun a => V a y)) := by
    funext a
    exact Fin.cases rfl (fun _ => rfl) a
  have hWcov (i a : Fin (n + 2)) : (metricCov g) (fun y => W i a y) x = 0 := by
    exact Fin.cases (hVcov i) (fun a => hVcov (i.succAbove a)) a
  let f : Fin (n + 2) → M → ℝ := fun i y => A y (fun a => W i a y)
  have hf (i : Fin (n + 2)) : MDifferentiableAt I 𝓘(ℝ) (f i) x :=
    (contMDiff_tensor0SField_eval A (W i)).mdifferentiableAt (by simp)
  have hfun : (fun y => B y (fun a => V a y)) =
      fun y => ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) * f i y := by
    funext y
    have h := exteriorDerivative_apply_eq_metricNabla g α y (fun a => V a y)
    change B y (fun a => V a y) = ∑ i : Fin (n + 2), (-1 : ℝ) ^ (i : ℕ) *
      A y (Fin.cons (V i y) (i.removeNth (fun a => V a y))) at h
    simpa only [f, hW] using h
  have hB := mvfderiv_tensor0SField_eval_of_cov_zero (metricCov g) B V x hVcov X
  simp only [hVx] at hB
  change mvfderiv I (fun y => B y (fun a => V a y)) x X =
    metricNabla0S g B x (Fin.cons X v) at hB
  change metricNabla0S g B x (Fin.cons X v) = _
  have hcf (i : Fin (n + 2)) : MDifferentiableAt I 𝓘(ℝ)
      (fun y => (-1 : ℝ) ^ (i : ℕ) * f i y) x := mdifferentiableAt_const.mul (hf i)
  rw [← hB, hfun, derivative_sum (fun (i : Fin (n + 2)) y => (-1 : ℝ) ^ (i : ℕ) * f i y) X hcf]
  apply Finset.sum_congr rfl
  intro i _
  rw [mvfderiv_fun_mul mdifferentiableAt_const (hf i), mvfderiv_const]
  have hi := mvfderiv_tensor0SField_eval_of_cov_zero (metricCov g) A (W i) x (hWcov i) X
  rw [hW i x] at hi
  simp only [hVx] at hi
  change (-1 : ℝ) ^ (i : ℕ) * mvfderiv I (f i) x X + f i x * 0 = _
  rw [mul_zero, add_zero, hi]
  rfl

end DifferentialGeometry.DifferentialForm
