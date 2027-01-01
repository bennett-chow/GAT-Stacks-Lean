import Continuation.SignatureMetricTraceDerivative.GramTrace
import Continuation.SignatureMetricTraceDerivative.ParallelEvaluation

/-! Differentiation of the original metric trace, proved using actual parallel first jets. -/
noncomputable section
open Bundle Filter DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Geometry.Curvature
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Tensor.RSTensor
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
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

/-- The derivative of the original metric trace is the inverse-metric contraction
of the original total covariant derivative, for any metric-compatible connection. -/
theorem mvfderiv_metricTracePair0SAt [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : Geometry.Connection.IsMetricCompatible cov g)
    (A : Tensor0SField ∞ 2 (I := I) (M := M))
    {ι : Type*} [Fintype ι] [DecidableEq ι] (x : M)
    (b : Module.Basis ι ℝ (TangentSpace I x)) (gInv : ι → ι → ℝ)
    (hinv : MetricInverseInBasis g x b gInv) (X : TangentSpace I x) :
    mvfderiv I (fun y => metricTracePair0SAt g (A y)) x X =
      ∑ i, ∑ j, gInv i j *
        totalNabla0SFun 2 cov A x (Fin.cons X (vec2 (b i) (b j))) := by
  choose V hVx hVcov using fun i => TensorLieDeriv.exists_cov_zero_at cov x (b i)
  let G : M → Matrix ι ι ℝ := fun y i j => g.inner y (V i y) (V j y)
  have hG (i j : ι) : HasMFDerivAt I 𝓘(ℝ) (fun y => G y i j) x 0 :=
    hasMFDerivAt_metricGram_zero cov g hmc V x hVcov i j
  have hdet : (G x).det ≠ 0 := by
    simpa only [G, hVx] using det_metricGram_basis_ne_zero g x b
  have hdG (i j : ι) : HasMFDerivAt I 𝓘(ℝ) (fun y => (G y)⁻¹ i j) x 0 :=
    Matrix.hasMFDerivAt_inv_apply_zero G hG hdet i j
  have hnear : ∀ᶠ y in 𝓝 x, (G y).det ≠ 0 :=
    (Matrix.hasMFDerivAt_det_zero G hG).continuousAt.eventually_ne hdet
  let W : ι → ι → Fin 2 → ContMDiffSection I E ∞ (TangentSpace I : M → Type _) :=
    fun i j => Fin.cons (V i) (Fin.cons (V j) Fin.elim0)
  have hW (i j : ι) (y : M) : (fun a => W i j a y) = vec2 (V i y) (V j y) := by
    funext a
    fin_cases a <;> rfl
  have hA (i j : ι) : MDifferentiableAt I 𝓘(ℝ)
      (fun y => A y (vec2 (V i y) (V j y))) x := by
    simpa only [hW] using (contMDiff_tensor0SField_eval A (W i j)).mdifferentiableAt (by simp)
  have hc (i j : ι) : MDifferentiableAt I 𝓘(ℝ)
      (fun y => (G y)⁻¹ i j * A y (vec2 (V i y) (V j y))) x :=
    (hdG i j).mdifferentiableAt.mul (hA i j)
  have hlocal : (fun y => metricTracePair0SAt g (A y)) =ᶠ[𝓝 x]
      (fun y => ∑ i, ∑ j, (G y)⁻¹ i j * A y (vec2 (V i y) (V j y))) := by
    filter_upwards [hnear] with y hy
    exact metricTracePair0SAt_eq_sum_gramInverse g y (fun i => V i y)
      (Module.finrank_eq_card_basis b).symm hy (A y)
  have hder (i j : ι) :
      mvfderiv I (fun y => (G y)⁻¹ i j * A y (vec2 (V i y) (V j y))) x X =
      gInv i j * totalNabla0SFun 2 cov A x (Fin.cons X (vec2 (b i) (b j))) := by
    rw [mvfderiv_fun_mul (hdG i j).mdifferentiableAt (hA i j)]
    have hz : mvfderiv I (fun y => (G y)⁻¹ i j) x X = 0 := by
      rw [mvfderiv, (hdG i j).mfderiv]
      rfl
    have heval := mvfderiv_tensor0SField_eval_of_cov_zero cov A (W i j) x
      (fun a => by fin_cases a <;> exact hVcov _) X
    simp only [hW, hVx] at heval
    have hinv' : (G x)⁻¹ i j = gInv i j := by
      simpa only [G, hVx] using (metricInverseInBasis_eq_gramInverse g x b gInv hinv i j).symm
    change (G x)⁻¹ i j * mvfderiv I (fun y => A y (vec2 (V i y) (V j y))) x X +
      A x (vec2 (V i x) (V j x)) * mvfderiv I (fun y => (G y)⁻¹ i j) x X = _
    rw [hz, mul_zero, add_zero, hinv', heval]
  have hsum (i : ι) : MDifferentiableAt I 𝓘(ℝ)
      (fun y => ∑ j, (G y)⁻¹ i j * A y (vec2 (V i y) (V j y))) x := by
    have heq : (fun y => ∑ j, (G y)⁻¹ i j * A y (vec2 (V i y) (V j y))) =
        ∑ j, (fun y => (G y)⁻¹ i j * A y (vec2 (V i y) (V j y))) := by
      funext y
      exact (Finset.sum_apply y (Finset.univ : Finset ι)
        (fun j y => (G y)⁻¹ i j * A y (vec2 (V i y) (V j y)))).symm
    rw [heq]
    exact (HasMFDerivAt.sum (t := Finset.univ) (fun j _ => (hc i j).hasMFDerivAt)).mdifferentiableAt
  have hdlocal : mvfderiv I (fun y => metricTracePair0SAt g (A y)) x X =
      mvfderiv I (fun y => ∑ i, ∑ j, (G y)⁻¹ i j * A y (vec2 (V i y) (V j y))) x X := by
    unfold mvfderiv
    rw [hlocal.mfderiv_eq]
    rfl
  rw [hdlocal, derivative_sum _ X hsum]
  apply Finset.sum_congr rfl
  intro i _
  rw [derivative_sum _ X (hc i)]
  exact Finset.sum_congr rfl fun j _ => hder i j

end DifferentialGeometry.Tensor.RSTensor
