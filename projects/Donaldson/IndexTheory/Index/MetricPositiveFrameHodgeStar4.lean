import IndexTheory.Index.SmoothSelfDualGreen4
import IndexTheory.Index.SmoothDPlus4
import Mathlib.Tactic.Linter

/-! Match the owner's intrinsic geometric Hodge star with the original Pro
six physical coordinates in an actual positively oriented metric frame.
The frame/orientation equality remains explicit. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.MetricPositiveFrameHodgeStar4
open Bundle DifferentialGeometry DifferentialGeometry.DifferentialForm
open Spin4 Spin4.VariationWeitzenbock4 Spin4.IntrinsicCurvatureAction4
open MetricComplexTwoForm4 MetricTwoFormRange4 SmoothDPlus4 CurvatureCoordinates4
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The actual smooth star has the original complementary-pair matrix. -/
theorem real_star_coordinates (α : DifferentialForm I M 2) (x : M)
    (b : Module.Basis (Fin 4) ℝ (TangentSpace I x))
    (hb : ∀ i j, g.inner x (b i) (b j) = if i = j then 1 else 0)
    (hp : b.orientation = o.orientation x) :
    twoFormCoordinates (metricHodgeStarTwoForm g o α x) b =
      let a := twoFormCoordinates (α x) b
      ![a 5,-a 4,a 3,a 2,-a 1,a 0] := by
  let : NormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology
  let : SeminormedAddCommGroup (TangentSpace I x) :=
    (tangentMetricData g x).metric.toNormedAddCommGroupOfTopology.toSeminormedAddCommGroup
  let : InnerProductSpace ℝ (TangentSpace I x) :=
    (tangentMetricData g x).metric.toInnerProductSpaceOfTopology
  have h := metric_hodgeStar_twoFormCoordinates g o x b hb hp
    ((exteriorPower.musicalEquiv 2).symm (α x))
  rw [ContinuousLinearEquiv.apply_symm_apply] at h
  exact h

/-- Multiplication by i and the original C6 star commute with the geometric
star, with no sign change or additional half factor. -/
theorem imaginary_star_coordinates (α : DifferentialForm I M 2) (x : M)
    (p : MetricTangentCoframe g x)
    (hp : (metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p).orientation =
      o.orientation x) :
    tangentCoordinatesEquiv g x p
      (mapRealTwoForm (Complex.I • Complex.ofRealCLM) (metricHodgeStarTwoForm g o α) x) =
      starOperator (tangentCoordinatesEquiv g x p
        (mapRealTwoForm (Complex.I • Complex.ofRealCLM) α x)) := by
  let b := metricCoframeBasis (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis g p
  have hb := metricCoframeBasis_inner (EuclideanSpace.basisFun (Fin 4) ℝ) g p
  have h := real_star_coordinates g o α x b hb hp
  have hbi (i : Fin 4) : b i = (p.toContinuousLinearEquiv g).symm (EuclideanSpace.single i 1) := by
    simp only [b,metricCoframeBasis,Module.Basis.map_apply,
      OrthonormalBasis.coe_toBasis,EuclideanSpace.basisFun_apply]
    rfl
  rw [tangentCoordinatesEquiv_apply,tangentCoordinatesEquiv_apply]
  ext j
  have hj := congrFun h j
  fin_cases j <;>
    simp [twoFormCoordinates,pairLeft,pairRight] at hj <;>
    simp [coordinates,complexFormCoordinates,TwoFormRepresentation4.pairFirst,
      TwoFormRepresentation4.pairSecond,starOperator_apply,mapRealTwoForm_apply,
      ← hbi,hj]

end IndexTheory.Index.MetricPositiveFrameHodgeStar4
#lint- only unusedArguments simpNF checkType synTaut
