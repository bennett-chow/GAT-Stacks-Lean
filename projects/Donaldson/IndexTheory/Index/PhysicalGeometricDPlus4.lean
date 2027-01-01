import IndexTheory.Index.MetricPositiveFrameHodgeStar4
import IndexTheory.Index.SmoothOneFormCovector4
import Mathlib.Tactic.Linter

/-! Exact square from the genuine geometric positive-star exterior derivative
to the original physical imaginary d-plus operator. Orientation is tied to the
actual selected metric spin frame, and the factor i occurs exactly once. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhysicalGeometricDPlus4
open Bundle DifferentialGeometry DifferentialGeometry.DifferentialForm
open Spin4 Spin4.VariationWeitzenbock4 MetricComplexTwoForm4 MetricTwoFormRange4
open SmoothDPlus4 SmoothOneFormCovector4 SmoothSelfDualGreen4 MetricPositiveFrameHodgeStar4
open scoped Manifold ContDiff
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

theorem mapRealTwoForm_positivePart (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (L : ℝ →L[ℝ] ℂ)
    (α : DifferentialForm I M 2) (x : M) :
    mapRealTwoForm L (positivePart g o α) x = (1 / 2 : ℝ) •
      (mapRealTwoForm L α x + mapRealTwoForm L (metricHodgeStarTwoForm g o α) x) := by
  ext v
  change L ((1 / 2 : ℝ) • (α x v + metricHodgeStarTwoForm g o α x v)) = _
  rw [map_smul,map_add]
  rfl

variable [I.Boundaryless]
  {ι : Type*} (C : SpinCCocycle4 I M ι) (g : SmoothRiemannianMetric I M)
  (q : ι → ∀ x : M, MetricTangentCoframe g x)
  (hm : MatchesMetricCoframes (C := C) g q)
  (hq : ∀ i, ∀ v : R4, ContMDiffOn I I.tangent ∞
    (fun y => (⟨y, ((q i y).toContinuousLinearEquiv g).symm v⟩ : TangentBundle I M))
    (C.baseSet i))
  (o : ManifoldOrientation I M 4)
  (hp : ∀ x, (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis
    g (q (C.indexAt x) x)).orientation = o.orientation x)

include hp in
theorem dPlus_toCovector (α : DifferentialForm I M 1) :
    dPlus C g q hm hq (toCovector α) = fromComplexForm C g q hm hq
      (mapRealTwoForm (Complex.I • Complex.ofRealCLM) (geometricDPlus g o α)) := by
  have he : imaginaryExterior (toCovector α) =
      mapRealTwoForm (Complex.I • Complex.ofRealCLM) (exteriorDerivative α) := by
    unfold imaginaryExterior
    rw [realExterior_toCovector]
  ext x
  change (show C6 from dPlus C g q hm hq (toCovector α) x) = _
  rw [dPlus_value,he]
  change (1 / 2 : ℝ) •
    (tangentCoordinatesEquiv g x (q (C.indexAt x) x)
      (mapRealTwoForm (Complex.I • Complex.ofRealCLM) (exteriorDerivative α) x) +
    starOperator (tangentCoordinatesEquiv g x (q (C.indexAt x) x)
      (mapRealTwoForm (Complex.I • Complex.ofRealCLM) (exteriorDerivative α) x))) =
    tangentCoordinatesEquiv g x (q (C.indexAt x) x)
      (mapRealTwoForm (Complex.I • Complex.ofRealCLM)
        (positivePart g o (exteriorDerivative α)) x)
  rw [mapRealTwoForm_positivePart,LinearMapClass.map_smul_of_tower,map_add,
    imaginary_star_coordinates g o _ x _ (hp x)]

end IndexTheory.Index.PhysicalGeometricDPlus4
#lint- only unusedArguments simpNF checkType synTaut
