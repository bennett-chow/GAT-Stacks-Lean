import Continuation.SignatureExteriorEnergy.Integrated
import Continuation.SignatureFormCalculus.Wedge

/-! Integrating the original bundled wedge with metric star gives the exterior metric pairing. -/
noncomputable section
open Manifold DifferentialGeometry MeasureTheory
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff DifferentialForm
namespace IndexTheory
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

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

end IndexTheory
