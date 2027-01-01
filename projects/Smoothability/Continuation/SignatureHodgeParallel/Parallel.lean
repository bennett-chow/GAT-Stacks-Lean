import Continuation.SignatureMetricTraceDerivative.All
import Continuation.SignatureHodgeParallel.VolumeSquare

/-! The actual oriented metric volume is parallel for every metric-compatible connection. -/
noncomputable section
open Bundle DifferentialGeometry DifferentialGeometry.Tensor0SBundle
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.Geometry.Connection
open scoped Manifold ContDiff BigOperators
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  tangentSpaceNormedAddCommGroup x
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  tangentSpaceNormedSpace x

private theorem volume_eval_deriv_zero {n : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (hmc : IsMetricCompatible cov g)
    (o : ManifoldOrientation I M n)
    (V : Fin n → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (x : M) (hcov : ∀ i, cov (fun y => V i y) x = 0)
    (hv : metricVolumeFormAt g o x (fun i => V i x) ≠ 0) (X : TangentSpace I x) :
    mvfderiv I (fun y => metricVolumeFormAt g o y (fun i => V i y)) x X = 0 := by
  let A : Tensor0SField ∞ n (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection (metricVolumeForm g o)
  let f : M → ℝ := fun y => A y (fun i => V i y)
  have hf : MDifferentiableAt I 𝓘(ℝ) f x :=
    (contMDiff_tensor0SField_eval A V).mdifferentiableAt (by simp)
  let G : M → Matrix (Fin n) (Fin n) ℝ := fun y i j => g.inner y (V i y) (V j y)
  have hG : HasMFDerivAt I 𝓘(ℝ) (fun y => (G y).det) x 0 :=
    Matrix.hasMFDerivAt_det_zero G (hasMFDerivAt_metricGram_zero cov g hmc V x hcov)
  have he : (fun y => f y * f y) = fun y => (G y).det := by
    funext y
    change metricVolumeFormAt g o y (fun i => V i y) *
      metricVolumeFormAt g o y (fun i => V i y) = _
    rw [← pow_two]
    exact metricVolumeFormAt_sq g o y (fun i => V i y)
  have hd : mvfderiv I (fun y => f y * f y) x X = 0 := by
    rw [he]
    unfold mvfderiv
    rw [hG.mfderiv]
    rfl
  rw [mvfderiv_fun_mul hf hf] at hd
  change f x * mvfderiv I f x X + f x * mvfderiv I f x X = 0 at hd
  have hz : f x * mvfderiv I f x X = 0 := by linarith
  exact (mul_eq_zero.mp hz).resolve_left hv

private theorem volume_eval_deriv_zero_reindex {n : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (hmc : IsMetricCompatible cov g)
    (o : ManifoldOrientation I M n) (x : M)
    (b : Module.Basis (Fin n) ℝ (TangentSpace I x))
    (V : Fin n → ContMDiffSection I E ∞ (TangentSpace I : M → Type _))
    (hVx : ∀ i, V i x = b i) (hVcov : ∀ i, cov (fun y => V i y) x = 0)
    (t : Fin n → Fin n) (X : TangentSpace I x) :
    mvfderiv I (fun y => metricVolumeFormAt g o y (fun i => V (t i) y)) x X = 0 := by
  classical
  by_cases ht : Function.Injective t
  · have hvol : metricVolumeFormAt g o x (fun i => V (t i) x) ≠ 0 := by
      apply (metricVolumeFormAt_ne_zero_iff_linearIndependent g o x _).mpr
      simpa only [hVx, Function.comp_def] using b.linearIndependent.comp t ht
    exact volume_eval_deriv_zero cov g hmc o (fun i => V (t i)) x
      (fun i => hVcov (t i)) hvol X
  · obtain ⟨i, j, hij, hne⟩ := Function.not_injective_iff.mp ht
    have hz : (fun y => metricVolumeFormAt g o y (fun i => V (t i) y)) =
        fun _ : M => (0 : ℝ) := by
      funext y
      refine (metricVolumeFormAt g o y).map_eq_zero_of_eq _ (i := i) (j := j) ?_ hne
      rw [hij]
    rw [hz, mvfderiv_const]
    rfl

variable [T2Space M]

/-- Every metric-compatible connection preserves the original oriented metric volume.
No torsion, boundaryless, nonzero-dimension or smooth-connection premise is needed. -/
theorem metricVolumeForm_totalNabla_eq_zero_of_metricCompatible {n : ℕ}
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (g : SmoothRiemannianMetric I M) (hmc : IsMetricCompatible cov g)
    (o : ManifoldOrientation I M n) (x : M) :
    totalNabla0SFun n cov
      (AlternatingSection.toMultilinearSection (metricVolumeForm g o)) x = 0 := by
  classical
  have hn := o.dimension_eq
  subst n
  let A : Tensor0SField ∞ (Module.finrank ℝ E) (I := I) (M := M) :=
    AlternatingSection.toMultilinearSection (metricVolumeForm g o)
  change totalNabla0SFun _ cov A x = 0
  let b := Module.finBasis ℝ (TangentSpace I x)
  choose V hVx hVcov using fun i => TensorLieDeriv.exists_cov_zero_at cov x (b i)
  apply ContinuousMultilinearMap.toMultilinearMap_injective
  apply Module.Basis.ext_multilinear (fun _ => b)
  intro w
  let t : Fin (Module.finrank ℝ E) → Fin (Module.finrank ℝ E) := fun i => w i.succ
  let W : Fin (Module.finrank ℝ E) →
      ContMDiffSection I E ∞ (TangentSpace I : M → Type _) := fun i => V (t i)
  have hWcov (i) : cov (fun y => W i y) x = 0 := hVcov (t i)
  have hW (i) : W i x = b (t i) := hVx (t i)
  have he := mvfderiv_tensor0SField_eval_of_cov_zero cov A W x hWcov (b (w 0))
  have hw : Fin.cons (b (w 0)) (fun i => W i x) = fun i => b (w i) := by
    funext i
    exact Fin.cases rfl (fun i => hW i) i
  rw [hw] at he
  change totalNabla0SFun _ cov A x (fun i => b (w i)) = 0
  rw [← he]
  exact volume_eval_deriv_zero_reindex cov g hmc o x b V hVx hVcov t (b (w 0))

/-- The original Levi-Civita connection preserves the original metric volume in every dimension. -/
theorem metricVolumeForm_totalNabla_eq_zero {n : ℕ}
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M n) (x : M) :
    totalNabla0SFun n (LeviCivita g)
      (AlternatingSection.toMultilinearSection (metricVolumeForm g o)) x = 0 :=
  metricVolumeForm_totalNabla_eq_zero_of_metricCompatible (LeviCivita g) g
    (leviCivitaConnectionOfMetric_isMetricCompatible g) o x

end IndexTheory
