import Continuation.SignatureExteriorEnergy.WedgeMetric
import Continuation.DiracOriginalIntegral.TopFormIntegral
import Continuation.SignatureHodgeCore.CovariantEnergy
import Continuation.SignatureAlternatingL2.FormRange

/-! The original exterior L² inner product on smooth forms and its tensor normalization. -/

noncomputable section
open Manifold DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff RealInnerProductSpace

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem form_zero_apply (k : ℕ) (x : M) : (0 : DifferentialForm I M k) x = 0 := rfl

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem form_add_apply {k : ℕ} (α β : DifferentialForm I M k) (x : M) :
    (α + β) x = α x + β x := rfl

omit [T2Space M] [FiniteDimensional ℝ E] in
private theorem form_smul_apply {k : ℕ} (c : ℝ) (α : DifferentialForm I M k) (x : M) :
    (c • α) x = c • α x := rfl

section
variable [SigmaCompactSpace M]

/-- The integrated canonical exterior inner product of smooth forms. -/
def metricFormL2Inner {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M k) : ℝ :=
  ∫ x, metricExteriorInnerAt g x (α x) (β x) ∂riemannianVolumeMeasure (I := I) (M := M) g

theorem metricFormL2Inner_symm {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α β : DifferentialForm I M k) : metricFormL2Inner g α β = metricFormL2Inner g β α := by
  unfold metricFormL2Inner
  simp_rw [metricExteriorInnerAt_symm g _ (α _) (β _)]

@[simp] theorem metricFormL2Inner_zero_left {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M k) : metricFormL2Inner g 0 α = 0 := by
  simp [metricFormL2Inner, form_zero_apply]

@[simp] theorem metricFormL2Inner_zero_right {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M k) : metricFormL2Inner g α 0 = 0 := by
  rw [metricFormL2Inner_symm, metricFormL2Inner_zero_left]

theorem metricFormL2Inner_self_nonneg {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M k) : 0 ≤ metricFormL2Inner g α α :=
  integral_nonneg fun x => metricExteriorInnerAt_self_nonneg g x (α x)

theorem metricFormL2Inner_smul_left {k : ℕ} (g : SmoothRiemannianMetric I M)
    (c : ℝ) (α β : DifferentialForm I M k) :
    metricFormL2Inner g (c • α) β = c * metricFormL2Inner g α β := by
  simp only [metricFormL2Inner, form_smul_apply, metricExteriorInnerAt_smul_left]
  exact integral_const_mul _ _

theorem metricFormL2Inner_smul_right {k : ℕ} (g : SmoothRiemannianMetric I M)
    (c : ℝ) (α β : DifferentialForm I M k) :
    metricFormL2Inner g α (c • β) = c * metricFormL2Inner g α β := by
  rw [metricFormL2Inner_symm, metricFormL2Inner_smul_left, metricFormL2Inner_symm g β α]

end

theorem integrable_metricExteriorInnerAt [CompactSpace M] {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M k) :
    Integrable (fun x => metricExteriorInnerAt g x (α x) (β x))
      (riemannianVolumeMeasure (I := I) (M := M) g) := by
  let _ := riemannianVolumeMeasure_isLocallyFiniteMeasure g
  simpa using (contMDiff_metricExteriorInnerAt g α β).continuous.continuousOn.integrableOn_compact
    isCompact_univ

theorem metricFormL2Inner_add_left [CompactSpace M] {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β γ : DifferentialForm I M k) :
    metricFormL2Inner g (α + β) γ = metricFormL2Inner g α γ + metricFormL2Inner g β γ := by
  simp only [metricFormL2Inner, form_add_apply, metricExteriorInnerAt_add_left]
  exact integral_add (integrable_metricExteriorInnerAt g α γ)
    (integrable_metricExteriorInnerAt g β γ)

theorem metricFormL2Inner_add_right [CompactSpace M] {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β γ : DifferentialForm I M k) :
    metricFormL2Inner g α (β + γ) = metricFormL2Inner g α β + metricFormL2Inner g α γ := by
  rw [metricFormL2Inner_symm, metricFormL2Inner_add_left,
    metricFormL2Inner_symm g β α, metricFormL2Inner_symm g γ α]

/-- The integrated exterior pairing is positive definite on smooth forms. -/
@[simp] theorem metricFormL2Inner_self_eq_zero [CompactSpace M] {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α : DifferentialForm I M k) :
    metricFormL2Inner g α α = 0 ↔ α = 0 := by
  let _ := riemannianVolumeMeasure_isOpenPosMeasure g
  constructor
  · intro h
    have hae := (integral_eq_zero_iff_of_nonneg
      (fun x => metricExteriorInnerAt_self_nonneg g x (α x))
      (integrable_metricExteriorInnerAt g α α)).mp h
    have he := (contMDiff_metricExteriorInnerAt g α α).continuous.ae_eq_iff_eq
      (riemannianVolumeMeasure (I := I) (M := M) g) continuous_const |>.mp hae
    apply ContMDiffSection.ext
    intro x
    exact (metricExteriorInnerAt_self_eq_zero g x (α x)).mp (congrFun he x)
  · rintro rfl
    exact metricFormL2Inner_zero_left g 0

section
variable [SigmaCompactSpace M]

theorem metricFormL2Inner_hodgeStarOneForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : DifferentialForm I M 1) :
    metricFormL2Inner g (metricHodgeStarOneForm g o α) (metricHodgeStarOneForm g o β) =
      metricFormL2Inner g α β := by
  simp only [metricFormL2Inner, metricExteriorInnerAt_hodgeStarOneForm]

theorem metricFormL2Inner_hodgeStarTwoForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : DifferentialForm I M 2) :
    metricFormL2Inner g (metricHodgeStarTwoForm g o α) (metricHodgeStarTwoForm g o β) =
      metricFormL2Inner g α β := by
  simp only [metricFormL2Inner, metricExteriorInnerAt_hodgeStarTwoForm]

theorem metricFormL2Inner_hodgeStarThreeForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : DifferentialForm I M 3) :
    metricFormL2Inner g (metricHodgeStarThreeForm g o α) (metricHodgeStarThreeForm g o β) =
      metricFormL2Inner g α β := by
  simp only [metricFormL2Inner, metricExteriorInnerAt_hodgeStarThreeForm]

end

namespace Analysis
open DifferentialGeometry.Tensor0SBundle DifferentialGeometry.TensorMetric
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Analysis.Parabolic.TensorSpectral
variable [CompactSpace M]

omit [T2Space M] in
private theorem smoothFormToTensor_inner_pointwise {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M k) (x : M) :
    tensorInnerPointwise g 0 k x ((smoothFormToTensor g α).toFun x)
      ((smoothFormToTensor g β).toFun x) =
      (k.factorial : ℝ) * metricExteriorInnerAt g x (α x) (β x) := by
  have h (γ : DifferentialForm I M k) :
      (smoothFormToTensor g γ).toSection x (unitTensor (I := I) x) =
        (γ x).toContinuousMultilinearMap := by
    ext v
    change (1 : ℝ) • γ x v = γ x v
    exact one_smul _ _
  change tensorInnerPointwise g 0 k x (TensorRSSpace.toModel ((smoothFormToTensor g α).toSection x))
      (TensorRSSpace.toModel ((smoothFormToTensor g β).toSection x)) = _
  rw [tensorInnerPointwise_zero_upper_eq_inner0S, h, h,
    inner0S_eq_factorial_mul_metricExteriorInnerAt]

/-- The tensor L² pairing counts each exterior coefficient a degree factorial times. -/
theorem smoothFormToTensor_inner {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M k) :
    ⟪(smoothFormToTensor g α : TensorL2 0 k g), (smoothFormToTensor g β : TensorL2 0 k g)⟫ =
      (k.factorial : ℝ) * metricFormL2Inner g α β := by
  rw [UniformSpace.Completion.inner_coe, SmoothCcTensor.inner_def]
  unfold tensorL2Inner metricFormL2Inner
  simp_rw [smoothFormToTensor_inner_pointwise]
  exact integral_const_mul _ _

/-- The canonical alternating L² range has the same ordered-tensor normalization. -/
theorem smoothFormToAlternatingL2_inner {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β : DifferentialForm I M k) :
    ⟪smoothFormToAlternatingL2 g k α, smoothFormToAlternatingL2 g k β⟫ =
      (k.factorial : ℝ) * metricFormL2Inner g α β :=
  smoothFormToTensor_inner g α β

end Analysis
end IndexTheory
