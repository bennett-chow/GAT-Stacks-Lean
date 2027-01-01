import Continuation.SignaturePontryaginLimit.Signature
import Continuation.SignatureVolumeIntegral.IndexDensity

/-! The native chiral index and divisibility of the original four-manifold signature. -/
noncomputable section
open DifferentialGeometry DifferentialGeometry.Topology IndexTheory IndexTheory.Analysis
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff
namespace Smoothability
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The native positive chiral Fredholm index is minus one eighth of the integral
intersection signature for the spin lift's tangent orientation. -/
theorem positiveSpinorH1Dirac_index_eq_neg_eighth_intersectionSignature (s : TangentSpinLift I₄ M) :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) = -(1 / 8 : ℝ) *
      (intersectionSignature (tangentOrientedIntegralClass s.manifoldOrientation)
        (tangentOrientedIntegralClass_isFundamental s.manifoldOrientation) : ℝ) := by
  have h := intersectionSignature_eq_third_integral_pontryaginForm s.metric s.manifoldOrientation
  rw [pontryaginForm_spinLift] at h
  rw [SpinSpinCCompatibility.positiveSpinorH1Dirac_index_eq_originalIntegral_pontryagin s, h]
  ring

/-- The original index and signature obey the integral signed identity. -/
theorem eight_mul_positiveSpinorH1Dirac_index_eq_neg_intersectionSignature
    (s : TangentSpinLift I₄ M) :
    8 * s.positiveSpinorH1Dirac.toLinearMap.index =
      -intersectionSignature (tangentOrientedIntegralClass s.manifoldOrientation)
        (tangentOrientedIntegralClass_isFundamental s.manifoldOrientation) := by
  have h := positiveSpinorH1Dirac_index_eq_neg_eighth_intersectionSignature s
  have hz : 8 * (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      -(intersectionSignature (tangentOrientedIntegralClass s.manifoldOrientation)
        (tangentOrientedIntegralClass_isFundamental s.manifoldOrientation) : ℝ) := by linarith
  exact_mod_cast hz

/-- Sixteen divides the integral signature taken in the native spin tangent orientation. -/
theorem sixteen_dvd_tangentOriented_intersectionSignature (s : TangentSpinLift I₄ M) :
    (16 : ℤ) ∣ intersectionSignature (tangentOrientedIntegralClass s.manifoldOrientation)
      (tangentOrientedIntegralClass_isFundamental s.manifoldOrientation) := by
  obtain ⟨n, hn⟩ := s.even_index_positiveSpinorH1Dirac
  have h := positiveSpinorH1Dirac_index_eq_neg_eighth_intersectionSignature s
  have he : (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) = (n : ℝ) + (n : ℝ) := by
    exact_mod_cast hn
  refine ⟨-n, ?_⟩
  have hσ : (intersectionSignature (tangentOrientedIntegralClass s.manifoldOrientation)
      (tangentOrientedIntegralClass_isFundamental s.manifoldOrientation) : ℝ) =
        16 * (-(n : ℝ)) := by linarith
  exact_mod_cast hσ

/-- The smooth spin signature divisibility holds for every original integral fundamental
class of the underlying simply connected four-manifold, in either choice of orientation. -/
theorem sixteen_dvd_intersectionSignature_of_tangentSpinLift
    (s : TangentSpinLift I₄ M) (u : integralSingularHomology 4 M) (hu : IsFundamentalClass4 u) :
    (16 : ℤ) ∣ intersectionSignature u hu := by
  have h := sixteen_dvd_tangentOriented_intersectionSignature s
  rcases fundamentalClass4_eq_tangentOriented_or_neg s.manifoldOrientation u hu with hpos | hneg
  · subst u
    exact h
  · subst u
    rw [intersectionSignature_neg (tangentOrientedIntegralClass s.manifoldOrientation)
      (tangentOrientedIntegralClass_isFundamental s.manifoldOrientation)]
    exact dvd_neg.mpr h

end Smoothability
