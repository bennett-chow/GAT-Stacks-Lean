import IndexTheory.Index.ProPositiveCalibration
import IndexTheory.Index.CalibratedNegativeHodge4
import Mathlib.Tactic.Linter

/-! Choose the analytic orientation for the original supplied fundamental class.
The Air's primitive coefficient-one model and the Pro's geometric-choice theorem
supply the calibration; negative Hodge vanishing follows for every actual metric.
No orientation, local normalization, or harmonic-vanishing premise is supplied. -/
noncomputable section
set_option Elab.async false
set_option maxHeartbeats 10000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.SuppliedNegativeHodge4
open DifferentialGeometry DifferentialGeometry.Topology DifferentialGeometry.DifferentialForm
open IndexTheory.Donaldson IndexTheory.DeRham IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open CalibratedNegativeHodge4
open scoped Manifold ContDiff
local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold I₄ ∞ M]
  [SimplyConnectedSpace M]
  (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u)
  (hneg : PositiveDefinite (-intersectionForm u))

include hu hneg in
theorem exists_negative_analytic_orientation :
    ∃ o : ManifoldOrientation I₄ M 4,
      IntegralTangentChartCalibration4 o u ∧
      (∀ g : SmoothRiemannianMetric I₄ M,
        IsDeRhamFundamentalClass g o
          (OriginalSmoothCoefficientHomology.smoothCoefficientHomology I₄ 4 u)) ∧
      (∀ g : SmoothRiemannianMetric I₄ M,
        (-(LinearMap.BilinMap.toQuadraticMap (deRhamTwoFormPairing g o))).PosDef) ∧
      (∀ (g : SmoothRiemannianMetric I₄ M)
        (α : (metricHodgeLaplacianTwoForm g o).ker),
        metricHodgeStarHarmonicTwoForm g o α = α → α = 0) := by
  obtain ⟨o, hc, hg⟩ :=
    SpinCIndexProPositiveCalibration.exists_analytic_orientation_for_supplied_u u hu
  refine ⟨o, hc, hg, ?_, ?_⟩
  · intro g
    exact deRham_negative g o u hu hneg (hg g)
  · intro g α hα
    exact selfDual_harmonic_eq_zero g o u hu hneg (hg g) α hα

end IndexTheory.Index.SuppliedNegativeHodge4
#lint- only unusedArguments simpNF checkType synTaut
