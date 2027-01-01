import IndexTheory.Geometry.MetricFormPairing
import IndexTheory.Integration.TopFormIntegral

noncomputable section
open Manifold DifferentialGeometry MeasureTheory Set
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff DifferentialForm

namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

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
  simp [metricFormL2Inner, DifferentialForm.zero_apply]

@[simp] theorem metricFormL2Inner_zero_right {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M k) : metricFormL2Inner g α 0 = 0 := by
  rw [metricFormL2Inner_symm, metricFormL2Inner_zero_left]

theorem metricFormL2Inner_self_nonneg {k : ℕ} (g : SmoothRiemannianMetric I M)
    (α : DifferentialForm I M k) : 0 ≤ metricFormL2Inner g α α :=
  integral_nonneg fun x => metricExteriorInnerAt_self_nonneg g x (α x)

theorem metricFormL2Inner_smul_left {k : ℕ} (g : SmoothRiemannianMetric I M)
    (c : ℝ) (α β : DifferentialForm I M k) :
    metricFormL2Inner g (c • α) β = c * metricFormL2Inner g α β := by
  simp only [metricFormL2Inner, DifferentialForm.smul_apply, metricExteriorInnerAt_smul_left]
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
  let _ := riemannianVolumeMeasure_isFiniteMeasureOnCompacts g
  simpa using (contMDiff_metricExteriorInnerAt g α β).continuous.continuousOn.integrableOn_compact
    isCompact_univ

theorem metricFormL2Inner_add_left [CompactSpace M] {k : ℕ}
    (g : SmoothRiemannianMetric I M) (α β γ : DifferentialForm I M k) :
    metricFormL2Inner g (α + β) γ = metricFormL2Inner g α γ + metricFormL2Inner g β γ := by
  simp only [metricFormL2Inner, DifferentialForm.add_apply, metricExteriorInnerAt_add_left]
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

/-- Integrating wedge with metric star gives the canonical exterior L² pairing. -/
theorem integralTopForm_wedge_metricHodgeStarOneForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : DifferentialForm I M 1) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos
      (by rw [o.dimension_eq]; norm_num)
    integralTopForm g o (α ∧ metricHodgeStarOneForm g o β) = metricFormL2Inner g α β := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => topFormDensity_eq_of_eq_smul g o _ x _
    (wedge_metricHodgeStarOneForm_apply g o α β x)

/-- Integrating wedge with metric star gives the canonical exterior L² pairing. -/
theorem integralTopForm_wedge_metricHodgeStarTwoForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : DifferentialForm I M 2) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos
      (by rw [o.dimension_eq]; norm_num)
    integralTopForm g o (α ∧ metricHodgeStarTwoForm g o β) = metricFormL2Inner g α β := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => topFormDensity_eq_of_eq_smul g o _ x _
    (wedge_metricHodgeStarTwoForm_apply g o α β x)

/-- Integrating wedge with metric star gives the canonical exterior L² pairing. -/
theorem integralTopForm_wedge_metricHodgeStarThreeForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : DifferentialForm I M 3) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos
      (by rw [o.dimension_eq]; norm_num)
    integralTopForm g o (α ∧ metricHodgeStarThreeForm g o β) = metricFormL2Inner g α β := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  apply integral_congr_ae
  exact Filter.Eventually.of_forall fun x => topFormDensity_eq_of_eq_smul g o _ x _
    (wedge_metricHodgeStarThreeForm_apply g o α β x)

/-- The wedge pairing of two-forms is the L² pairing with metric star. -/
theorem integralTopForm_wedge_twoForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (α β : DifferentialForm I M 2) :
    let : Nontrivial E := Module.nontrivial_of_finrank_pos
      (by rw [o.dimension_eq]; norm_num)
    integralTopForm g o (α ∧ β) = metricFormL2Inner g α (metricHodgeStarTwoForm g o β) := by
  let : Nontrivial E := Module.nontrivial_of_finrank_pos
    (by rw [o.dimension_eq]; norm_num)
  rw [← integralTopForm_wedge_metricHodgeStarTwoForm,
    metricHodgeStarTwoForm_apply_twice]

end
end IndexTheory
