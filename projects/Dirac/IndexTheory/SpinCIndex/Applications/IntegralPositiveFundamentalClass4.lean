import IndexTheory.SpinCIndex.Applications.IntegralModelPrimitivity4
import IndexTheory.SpinCIndex.Applications.IntegralModelGeneratorReduction

/-!
# Positive original integral fundamental classes and their actual normalization

The fixed model simplex is now proved primitive. The already established exact
chart/translation calibration therefore gives the original local-generator
fundamental-class predicate and the actual de Rham normalization of the SAME
natural image. Compact assembly works componentwise, including the empty case.
-/
noncomputable section
open CategoryTheory TopologicalSpace Set
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory.DeRham
open scoped Manifold ContDiff
namespace IndexTheory.SpinCIndex.IntegralPositiveFundamentalClass4
open IntegralModelPrimitivity4 IntegralModelGeneratorReduction IntegralEuclideanModelSimplex
open IntegralTangentChartOrientation4 IntegralOrientedClassExistence4 IntegralRealSmoothHomology

theorem integralEuclideanModelSimplex_generator (n : ℕ) :
    Function.Bijective (fun z : ℤ => z • integralEuclideanModelSimplex n) := by
  let e := (integralEuclideanModelIso n).toLinearEquiv
  have h := Function.Bijective.of_comp_iff' e.bijective
    (fun z : ℤ => z • integralEuclideanModelSimplex n)
  have he : e (integralEuclideanModelSimplex n) = IntegralModelSimplex.integralModelSimplex n :=
    integralEuclideanModelIso_modelSimplex n
  apply h.mp
  simpa only [Function.comp_def, map_zsmul, he] using integralModelSimplex_generator n

local notation "E₄" => EuclideanSpace ℝ (Fin 4)
local notation "I₄" => 𝓘(ℝ, E₄)
variable {M : Type} [TopologicalSpace M] [T2Space M]
    [ChartedSpace E₄ M] [IsManifold I₄ ∞ M]

theorem isFundamentalClass4_of_integralTangentChartCalibration4
    (o : ManifoldOrientation I₄ M 4) (u : integralSingularHomology 4 M)
    (hcal : IntegralTangentChartCalibration4 o u) : Donaldson.IsFundamentalClass4 u :=
  (isFundamentalClass4_iff_model_generator o u hcal).mpr
    (fun _ => integralModelSimplex_four_generator)

theorem exists_unique_positive_integralFundamentalClass4 [CompactSpace M]
    (o : ManifoldOrientation I₄ M 4) :
    ∃! u : integralSingularHomology 4 M,
      IntegralTangentChartCalibration4 o u ∧ Donaldson.IsFundamentalClass4 u ∧
        ∀ g : SmoothRiemannianMetric I₄ M,
          IsDeRhamFundamentalClass g o (integralRealSmoothHomology I₄ 4 u) := by
  obtain ⟨u, hu, huniq⟩ := exists_unique_integralOrientedBallCalibration4 o
  have hc := (integralOrientedBallCalibration4_iff_tangentChart o u).mp hu
  refine ⟨u, ⟨hc, isFundamentalClass4_of_integralTangentChartCalibration4 o u hc,
    fun g => isDeRhamFundamentalClass_of_integralTangentChartCalibration4 g o u hc⟩, ?_⟩
  intro v hv
  exact huniq v ((integralOrientedBallCalibration4_iff_tangentChart o v).mpr hv.1)

end IndexTheory.SpinCIndex.IntegralPositiveFundamentalClass4
