import IndexTheory.Index.CalibratedNegativeHodge4
import IndexTheory.Hodge.SmoothHodgeGreenTwoForm
import Mathlib.Tactic.Linter

/-! Pro application of the owner's actual smooth Hodge Green map. Construct a
smooth d-plus primitive with closed Hodge dual from self-dual harmonic
vanishing. These are actual smooth differential forms; no Sobolev inverse or
boundedness premise is hidden in the construction. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SmoothSelfDualGreen4
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.Analysis
open scoped Manifold ContDiff
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M]
  (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)

/-- The actual geometric positive-star projection on smooth two-forms. -/
def positivePart : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 2 :=
  (1 / 2 : ℝ) • (LinearMap.id + (metricHodgeStarTwoForm g o).toLinearMap)

theorem positivePart_apply (α : DifferentialForm I M 2) :
    positivePart g o α = (1 / 2 : ℝ) • (α + metricHodgeStarTwoForm g o α) := rfl

theorem positivePart_selfDual (α : DifferentialForm I M 2) :
    metricHodgeStarTwoForm g o (positivePart g o α) = positivePart g o α := by
  rw [positivePart_apply,map_smul,map_add,metricHodgeStarTwoForm_apply_twice]
  rw [add_comm]

theorem positivePart_eq_self (α : DifferentialForm I M 2)
    (hα : metricHodgeStarTwoForm g o α = α) : positivePart g o α = α := by
  rw [positivePart_apply,hα,← two_smul ℝ α,smul_smul]
  norm_num

variable [I.Boundaryless]

theorem laplacian_positivePart (α : DifferentialForm I M 2) :
    metricHodgeLaplacianTwoForm g o (positivePart g o α) =
      positivePart g o (metricHodgeLaplacianTwoForm g o α) := by
  rw [positivePart_apply,map_smul,map_add,metricHodgeLaplacianTwoForm_hodgeStar,
    positivePart_apply]

/-- The actual smooth geometric d-plus, before imaginary spin-frame coordinates. -/
def geometricDPlus : DifferentialForm I M 1 →ₗ[ℝ] DifferentialForm I M 2 :=
  (positivePart g o).comp (exteriorDerivativeLinearMap (IM := I) (M := M) 1)

theorem twice_codifferential_dPlus (α : DifferentialForm I M 2)
    (hα : metricHodgeStarTwoForm g o α = α) :
    geometricDPlus g o ((2 : ℝ) • metricCodifferentialTwoForm g o α) =
      metricHodgeLaplacianTwoForm g o α := by
  have he := metricHodgeStarOneForm_codifferential g o α
  rw [hα] at he
  rw [metricHodgeLaplacianTwoForm_apply,← he,metricCodifferentialThreeForm_hodgeStar]
  change positivePart g o ((exteriorDerivativeLinearMap 1)
    ((2 : ℝ) • metricCodifferentialTwoForm g o α)) = _
  rw [map_smul,positivePart_apply,map_smul,← smul_add,smul_smul]
  norm_num
  rfl

variable [T2Space M] [CompactSpace M]

/-- The primitive is constructed from the owner's actual Green operator. -/
def primitive : DifferentialForm I M 2 →ₗ[ℝ] DifferentialForm I M 1 :=
  (2 : ℝ) • (metricCodifferentialTwoForm g o).comp
    ((positivePart g o).comp (smoothTwoFormCurvatureGreen g))

theorem primitive_apply (α : DifferentialForm I M 2) :
    primitive g o α = (2 : ℝ) • metricCodifferentialTwoForm g o
      (positivePart g o (smoothTwoFormCurvatureGreen g α)) := rfl

theorem primitive_hodgeDual_closed (α : DifferentialForm I M 2) :
    exteriorDerivative (metricHodgeStarOneForm g o (primitive g o α)) = 0 := by
  rw [primitive_apply,map_smul,metricHodgeStarOneForm_codifferential]
  change exteriorDerivativeLinearMap 3 ((2 : ℝ) • exteriorDerivative _) = 0
  rw [map_smul]
  change (2 : ℝ) • exteriorDerivative (exteriorDerivative _) = 0
  rw [exteriorDerivative_sq,smul_zero]

/-- Only the vanishing of the actual harmonic positive-star space is used.
The Green map, smoothness and both differential identities are constructed. -/
theorem primitive_rightInverse
    (hvanish : ∀ α : (metricHodgeLaplacianTwoForm g o).ker,
      metricHodgeStarHarmonicTwoForm g o α = α → α = 0)
    (α : DifferentialForm I M 2) (hα : metricHodgeStarTwoForm g o α = α) :
    geometricDPlus g o (primitive g o α) = α := by
  let η := positivePart g o (smoothTwoFormCurvatureKernelProjection g α)
  have hη : metricHodgeLaplacianTwoForm g o η = 0 := by
    rw [laplacian_positivePart,metricHodgeLaplacianTwoForm_smoothProjection,map_zero]
  have hs : metricHodgeStarHarmonicTwoForm g o ⟨η,hη⟩ = ⟨η,hη⟩ := by
    apply Subtype.ext
    exact positivePart_selfDual g o _
  have hz : η = 0 := congrArg Subtype.val (hvanish ⟨η,hη⟩ hs)
  change positivePart g o (smoothTwoFormCurvatureKernelProjection g α) = 0 at hz
  rw [primitive_apply,twice_codifferential_dPlus _ _ _ (positivePart_selfDual g o _),
    laplacian_positivePart,metricHodgeLaplacianTwoForm_smoothGreen,map_sub,
    positivePart_eq_self _ _ _ hα,hz,sub_zero]

end IndexTheory.Index.SmoothSelfDualGreen4
#lint- only unusedArguments simpNF checkType synTaut
