import IndexTheory.SpinCIndex.Applications.IntegralPositiveFundamentalClass4
import SpinCIndex.evidence.ProSignatureFormConsumer

/-!
# The signature formula for the SAME supplied original integral class

Positive original tangent-chart calibration now supplies both integral
primitivity and the actual normalization of the SAME natural smooth image.
The canonical cohomology comparison and full pairing theorem therefore
transfer Ayush's signature formula to the original double-cap signature.
No numerical signature or Chern-class comparison is assumed.
-/
noncomputable section
open Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open IndexTheory.Index IndexTheory.Analysis IndexTheory.DeRham
open scoped Manifold ContDiff TensorProduct
namespace IndexTheory.SpinCIndex.IntegralSignatureCalibration4
open IntegralPositiveFundamentalClass4 IntegralTangentChartOrientation4
open IntegralRealSmoothHomology IntegralRealSmoothComparison4 IntegralRealDeRhamPairing4
open ProSignatureCarrierConsumer

local notation "I₄" => 𝓘(ℝ, EuclideanSpace ℝ (Fin 4))
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold I₄ ∞ M]

theorem integralSignature_eq_metricPontryagin4
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    (u : DifferentialGeometry.Topology.integralSingularHomology 4 M)
    (hcal : IntegralTangentChartCalibration4 o u) :
    FiniteDimensional ℝ (RealH2 M) ∧
      (∀ a b, realIntersection u a b = realIntersection u b a) ∧
      (integralSignature u : ℝ) =
        (1 / 3 : ℝ) * integralTopForm g o (metricPontryaginFourForm g) := by
  have hu := isFundamentalClass4_of_integralTangentChartCalibration4 o u hcal
  let μ := integralRealSmoothHomology I₄ 4 u
  have hμ : IsDeRhamFundamentalClass g o μ :=
    isDeRhamFundamentalClass_of_integralTangentChartCalibration4 g o u hcal
  let Ψ := (integralRealDeRhamEquiv4 u hu).trans (deRhamEquiv I₄ (M := M) 2)
  apply ProSignatureFormConsumer.original_signature_eq_metricPontryagin_of_comparison g o u μ hμ Ψ
  intro a b
  change cupPairing μ (deRhamEquiv I₄ 2 (integralRealDeRhamEquiv4 u hu a))
    (deRhamEquiv I₄ 2 (integralRealDeRhamEquiv4 u hu b)) = _
  rw [AyushSignatureConsumer.cupPairing_deRhamEquiv g o μ hμ]
  exact integralRealDeRhamEquiv4_pairing_of_calibration g o u hu hμ a b

end IndexTheory.SpinCIndex.IntegralSignatureCalibration4
