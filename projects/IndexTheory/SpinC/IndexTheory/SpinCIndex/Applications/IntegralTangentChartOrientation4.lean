import IndexTheory.SpinCIndex.Applications.IntegralTangentChartNormalization
import IndexTheory.SpinCIndex.Applications.IntegralOrientedClassExistence4

/-!
# Supplied-class tangent-chart calibration and actual integration normalization

The supplied original integral class is retained. Its local restrictions
are calibrated through the ACTUAL chart/translation maps to the SAME
coefficient-one model simplex in standard Euclidean coordinates, with the
sign fixed by the original tangent trivialization. This condition is
proved equivalent to the earlier positive ball-simplex condition, hence
implies the actual de Rham fundamental-class normalization of its natural
coefficient/smooth image. Model-simplex primitivity remains separate.
-/
noncomputable section
open CategoryTheory TopologicalSpace Set Bundle
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open IntegralParamOrientation LocalHomologyTransition IntegralEuclideanModelSimplex
open IntegralTangentChartNormalization IntegralOrientedClassExistence4
open IntegralLocalOrientationCalibration4
local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]

open Classical in
def IntegralTangentChartCalibration4 (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M) : Prop :=
  ∀ (p x : M) (hx : x ∈ (chartAt E₄ p).source),
    (normalizedLocalHomologyIso 4 (chartAt E₄ p) x hx).hom.hom
      (integralAbsoluteToRelative 4 ({x}ᶜ : Set M) u) =
      if Orientation.map _
          ((trivializationAt E₄ (TangentSpace I₄) p).continuousLinearEquivAt ℝ x
            (by simpa only [TangentBundle.trivializationAt_baseSet] using hx)).toLinearEquiv
          (o.orientation x) = (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis.orientation
      then integralEuclideanModelSimplex 3 else -integralEuclideanModelSimplex 3

theorem integralOrientedBallCalibration4_iff_tangentChart
    (o : ManifoldOrientation I₄ M 4) (u : integralSingularHomology 4 M) :
    IntegralOrientedBallCalibration4 o u ↔ IntegralTangentChartCalibration4 o u := by
  rw [integralOrientedBallCalibration4_iff_localClass]
  constructor
  · intro h p x hx
    rw [h x]
    exact normalized_tangent_chart_class (m := 3) o p x hx
  · intro h x
    apply (normalizedLocalHomologyIso 4 (chartAt E₄ x) x (mem_chart_source E₄ x)).toLinearEquiv.injective
    exact (h x x (mem_chart_source E₄ x)).trans
      (normalized_tangent_chart_class (m := 3) o x x (mem_chart_source E₄ x)).symm

theorem isDeRhamFundamentalClass_of_integralTangentChartCalibration4 [CompactSpace M]
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (u : integralSingularHomology 4 M) (hcal : IntegralTangentChartCalibration4 o u) :
    IsDeRhamFundamentalClass g o (IntegralRealSmoothHomology.integralRealSmoothHomology I₄ 4 u) :=
  isDeRhamFundamentalClass_of_integralOrientedBallCalibration4 g o u
    ((integralOrientedBallCalibration4_iff_tangentChart o u).mpr hcal)

end IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
