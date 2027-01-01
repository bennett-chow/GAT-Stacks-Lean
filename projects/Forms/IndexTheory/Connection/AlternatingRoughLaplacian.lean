import IndexTheory.Connection.AlternatingCovariantDerivative
import DifferentialGeometry.Geometry.Operator.CovariantTensor
import DifferentialGeometry.Geometry.Connection.TensorNabla.Naturality.SlotPermutation
import DifferentialGeometry.Geometry.Connection.MetricTrace.CovariantDerivative

/-! # The rough connection Laplacian preserves alternating tensors -/
noncomputable section
open Bundle Manifold DifferentialGeometry
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor.RSTensor DifferentialGeometry.PDE.RicciFlow
open scoped Manifold ContDiff
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E

private theorem metricNabla_permute (g : SmoothRiemannianMetric I M)
    {k l : ℕ} (e : Fin k ≃ Fin l)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) k) :
    metricNabla0S g (Tensor0SField.domDomCongr ∞ e A) =
      Tensor0SField.domDomCongr ∞ (frontExtendEquiv e) (metricNabla0S g A) := by
  apply DFunLike.ext
  intro x
  exact totalNabla0SFun_domDomCongr (DifferentialGeometry.Geometry.Curvature.metricCov g) e A x

/-- Covariant slot permutations commute with the actual rough Laplacian. -/
theorem roughLap0SField_domDomCongr (g : SmoothRiemannianMetric I M)
    {k l : ℕ} (e : Fin k ≃ Fin l)
    (A : Tensor0SField (I := I) (M := M) (n := ∞) k) :
    roughLap0SField g (Tensor0SField.domDomCongr ∞ e A) =
      Tensor0SField.domDomCongr ∞ e (roughLap0SField g A) := by
  unfold roughLap0SField covDiv0SField
  rw [metricNabla_permute, metricNabla_permute,
    metricTraceFirstTwoField_domDomCongr_frontExtendEquiv]

private theorem rough_smul (g : SmoothRiemannianMetric I M) {k : ℕ}
    (c : ℝ) (A : Tensor0SField (I := I) (M := M) (n := ∞) k) :
    roughLap0SField g (c • A) = c • roughLap0SField g A := by
  unfold roughLap0SField covDiv0SField
  rw [metricNabla0S_smul, metricNabla0S_smul, metricTraceFirstTwoField_smul]

private theorem rough_form_alternating (g : SmoothRiemannianMetric I M) {k : ℕ}
    (α : DifferentialForm I M k) (x : M)
    (v : Fin k → TangentSpace I x) (i j : Fin k) (hv : v i = v j) (hij : i ≠ j) :
    roughLap0SField g (AlternatingSection.toMultilinearSection α) x v = 0 := by
  classical
  let A : Tensor0SField (I := I) (M := M) (n := ∞) k :=
    AlternatingSection.toMultilinearSection α
  have hA : Tensor0SField.domDomCongr ∞ (Equiv.swap i j) A = (-1 : ℝ) • A := by
    ext y w
    change α y (w ∘ Equiv.swap i j) = (-1 : ℝ) * α y w
    rw [neg_one_mul]
    exact (α y).toAlternatingMap.map_swap w hij
  have h := congrArg (fun T : Tensor0SField (I := I) (M := M) (n := ∞) k => T x v)
    (roughLap0SField_domDomCongr g (Equiv.swap i j) A)
  rw [hA, rough_smul] at h
  have he : v ∘ Equiv.swap i j = v := by
    funext q
    simp only [Function.comp_apply, Equiv.swap_apply_def]
    split_ifs with hi hj
    · subst q
      exact hv.symm
    · subst q
      exact hv
    · rfl
  change (-1 : ℝ) * roughLap0SField g A x v =
    roughLap0SField g A x (v ∘ Equiv.swap i j) at h
  rw [he] at h
  change roughLap0SField g A x v = 0
  linarith

/-- Normalized alternation leaves the actual rough Laplacian of a smooth form
unchanged, in every degree and dimension. -/
theorem roughLap0SField_form_alternatization
    (g : SmoothRiemannianMetric I M) {k : ℕ} (α : DifferentialForm I M k) :
    AlternatingSection.toMultilinearSection
      (MultilinearSection.alternatization
        (roughLap0SField g (AlternatingSection.toMultilinearSection α))) =
      roughLap0SField g (AlternatingSection.toMultilinearSection α) := by
  apply DFunLike.ext
  intro x
  let β : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ :=
    ⟨roughLap0SField g (AlternatingSection.toMultilinearSection α) x,
      rough_form_alternating g α x⟩
  exact congrArg ContinuousAlternatingMap.toContinuousMultilinearMap
    (ContinuousMultilinearMap.alternatizationCLM_apply_toContinuousMultilinearMap β)

end IndexTheory
