import Continuation.SignatureFirstOrderGreen.InnerCoordinates
import Continuation.SignatureMetricTraceDerivative.ParallelEvaluation
import Continuation.SignatureInducedConnection.Comparison

/-! Metric compatibility of the original induced connection in every tensor degree. -/
noncomputable section
open Bundle Filter DifferentialGeometry.Tensor.RSTensor
open scoped Manifold ContDiff Topology BigOperators
namespace DifferentialGeometry.Tensor0SBundle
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

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem prod_zero_derivative {ι : Type*} [Fintype ι] {x : M} (f : ι → M → ℝ)
    (h : ∀ i, HasMFDerivAt I 𝓘(ℝ) (f i) x 0) :
    HasMFDerivAt I 𝓘(ℝ) (fun y => ∏ i, f i y) x 0 := by
  classical
  have hp : HasMFDerivAt I 𝓘(ℝ) (∏ i, f i) x
      (∑ i : ι, (∏ j ∈ Finset.univ.erase i, f j x) •
        (0 : TangentSpace I x →L[ℝ] ℝ)) :=
    HasMFDerivAt.prod (t := Finset.univ) (fun i _ => h i)
  have heq : (fun y => ∏ i, f i y) = ∏ i, f i := by
    funext y
    exact (Finset.prod_apply y Finset.univ f).symm
  rw [heq]
  apply hp.congr_mfderiv
  change (∑ i : ι, (∏ j ∈ Finset.univ.erase i, f j x) •
    (0 : TangentSpace I x →L[ℝ] ℝ)) = 0
  simp only [smul_zero, Finset.sum_const_zero]

/-- A metric-compatible tangent connection induces the original product rule for the
original ordered covariant tensor metric, in every degree including zero. -/
theorem mvfderiv_inner0S [T2Space M]
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M)
    (hmc : Geometry.Connection.IsMetricCompatible cov g) (s : ℕ)
    (A B : Tensor0SField ∞ s (I := I) (M := M)) (x : M) (X : TangentSpace I x) :
    mvfderiv I (fun y => inner0S g y s (A y) (B y)) x X =
      inner0S g x s (cov.multilinear s (fun y => A y) x X) (B x) +
        inner0S g x s (A x) (cov.multilinear s (fun y => B y) x X) := by
  classical
  let b := Module.finBasis ℝ (TangentSpace I x)
  let ι := Fin (Module.finrank ℝ (TangentSpace I x))
  choose V hVx hVcov using fun i : ι => TensorLieDeriv.exists_cov_zero_at cov x (b i)
  let G : M → Matrix ι ι ℝ := fun y i j => g.inner y (V i y) (V j y)
  have hG (i j : ι) : HasMFDerivAt I 𝓘(ℝ) (fun y => G y i j) x 0 :=
    hasMFDerivAt_metricGram_zero cov g hmc V x hVcov i j
  have hdet : (G x).det ≠ 0 := by
    simpa only [G, hVx] using det_metricGram_basis_ne_zero g x b
  have hdG (i j : ι) : HasMFDerivAt I 𝓘(ℝ) (fun y => (G y)⁻¹ i j) x 0 :=
    Matrix.hasMFDerivAt_inv_apply_zero G hG hdet i j
  have hnear : ∀ᶠ y in 𝓝 x, (G y).det ≠ 0 :=
    (Matrix.hasMFDerivAt_det_zero G hG).continuousAt.eventually_ne hdet
  let P := fun (u v : Fin s → ι) y => ∏ a : Fin s, (G y)⁻¹ (u a) (v a)
  have hP (u v : Fin s → ι) : HasMFDerivAt I 𝓘(ℝ) (P u v) x 0 :=
    prod_zero_derivative _ (fun a => hdG (u a) (v a))
  let ae := fun (u : Fin s → ι) y => A y (fun a => V (u a) y)
  let be := fun (v : Fin s → ι) y => B y (fun a => V (v a) y)
  have hA (u : Fin s → ι) : MDifferentiableAt I 𝓘(ℝ) (ae u) x :=
    (contMDiff_tensor0SField_eval A (fun a => V (u a))).mdifferentiableAt (by simp)
  have hB (v : Fin s → ι) : MDifferentiableAt I 𝓘(ℝ) (be v) x :=
    (contMDiff_tensor0SField_eval B (fun a => V (v a))).mdifferentiableAt (by simp)
  have hDA (u : Fin s → ι) : mvfderiv I (ae u) x X =
      cov.multilinear s (fun y => A y) x X (fun a => V (u a) x) := by
    rw [mvfderiv_tensor0SField_eval_of_cov_zero cov A (fun a => V (u a)) x
      (fun a => hVcov (u a))]
    exact totalNabla0SFun_apply_eq_multilinear s cov A x X _
  have hDB (v : Fin s → ι) : mvfderiv I (be v) x X =
      cov.multilinear s (fun y => B y) x X (fun a => V (v a) x) := by
    rw [mvfderiv_tensor0SField_eval_of_cov_zero cov B (fun a => V (v a)) x
      (fun a => hVcov (v a))]
    exact totalNabla0SFun_apply_eq_multilinear s cov B x X _
  have hcard : Fintype.card ι = Module.finrank ℝ E :=
    (Module.finrank_eq_card_basis b).symm
  have hlocal : (fun y => inner0S g y s (A y) (B y)) =ᶠ[𝓝 x]
      (fun y => ∑ u, ∑ v, P u v y * ae u y * be v y) := by
    filter_upwards [hnear] with y hy
    exact inner0S_eq_sum_gramInverse g y (fun i => V i y) hcard hy s (A y) (B y)
  have hc (u v : Fin s → ι) : MDifferentiableAt I 𝓘(ℝ)
      (fun y => P u v y * ae u y * be v y) x :=
    ((hP u v).mdifferentiableAt.mul (hA u)).mul (hB v)
  have hsum (u : Fin s → ι) : MDifferentiableAt I 𝓘(ℝ)
      (fun y => ∑ v, P u v y * ae u y * be v y) x := by
    have heq : (fun y => ∑ v, P u v y * ae u y * be v y) =
        ∑ v : Fin s → ι, (fun y => P u v y * ae u y * be v y) := by
      funext y
      exact (Finset.sum_apply y (Finset.univ : Finset (Fin s → ι))
        (fun v y => P u v y * ae u y * be v y)).symm
    rw [heq]
    exact MDifferentiableAt.sum (t := Finset.univ) (fun v _ => hc u v)
  have hdlocal : mvfderiv I (fun y => inner0S g y s (A y) (B y)) x X =
      mvfderiv I (fun y => ∑ u, ∑ v, P u v y * ae u y * be v y) x X := by
    unfold mvfderiv
    rw [hlocal.mfderiv_eq]
    rfl
  rw [hdlocal, derivative_sum _ X hsum]
  erw [inner0S_eq_sum_gramInverse g x (fun i => V i x) hcard hdet,
    inner0S_eq_sum_gramInverse g x (fun i => V i x) hcard hdet,
    ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro u _
  rw [derivative_sum _ X (hc u), ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro v _
  erw [mvfderiv_fun_mul ((hP u v).mdifferentiableAt.mul (hA u)) (hB v),
    mvfderiv_fun_mul (hP u v).mdifferentiableAt (hA u)]
  change P u v x * ae u x * mvfderiv I (be v) x X +
      be v x * (P u v x * mvfderiv I (ae u) x X + ae u x * mvfderiv I (P u v) x X) =
    P u v x * (cov.multilinear s (fun y => A y) x X (fun a => V (u a) x)) * be v x +
      P u v x * ae u x * (cov.multilinear s (fun y => B y) x X (fun a => V (v a) x))
  have hp0 : mvfderiv I (P u v) x X = 0 := by
    rw [mvfderiv, (hP u v).mfderiv]
    rfl
  erw [hp0, hDA, hDB]
  ring

end DifferentialGeometry.Tensor0SBundle
