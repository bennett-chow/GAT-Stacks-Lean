import Continuation.DiracOriginalIntegral.IntegralComparison
import Continuation.DiracOriginalIntegral.NativeOrientation
import Continuation.DiracOriginalIntegral.NativeForm
import Continuation.DiracPontryagin.NativeIndex

/-! The original chiral Dirac index expressed using the original metric-density integral. -/
noncomputable section
open Bundle IndexTheory
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
  (s : TangentSpinLift 𝓘(ℝ, Euclidean4) M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual complex chiral Dirac index equals minus one twenty-fourth of the
original Pontryagin integral, using the original metric, orientation, form and measure. -/
theorem positiveSpinorH1Dirac_index_eq_originalIntegral_pontryagin :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (-(1 / 24 : ℝ)) * IndexTheory.integralTopForm s.metric s.manifoldOrientation
        s.pontryaginDifferentialForm := by
  rw [IndexTheory.integralTopForm_eq_intrinsic, s.equivOrientation_manifoldOrientation,
    s.differentialFormEquivSmoothForm_pontryaginDifferentialForm]
  exact positiveSpinorH1Dirac_index_eq_integralTopForm_pontryagin s

end Smoothability.SpinSpinCCompatibility
