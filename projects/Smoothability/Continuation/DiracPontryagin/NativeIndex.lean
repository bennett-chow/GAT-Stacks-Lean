import Continuation.DiracPontryagin.NativePontryagin
import Continuation.DiracCurvatureIntegral.NativeIndex

/-! The original chiral Dirac index and the original Pontryagin form. -/
noncomputable section
open Bundle IndexTheory
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [CompactSpace M] [T2Space M] [Nonempty M]
  (s : TangentSpinLift 𝓘(ℝ, Euclidean4) M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original positive chiral Dirac index is minus one twenty-fourth of the
intrinsic integral of the original Pontryagin differential form. -/
theorem positiveSpinorH1Dirac_index_eq_integralTopForm_pontryagin :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (-(1 / 24 : ℝ)) * TauCeti.integralTopForm s.topFormOrientation
        (fun x => pontryaginFormAt s.metric x) := by
  rw [s.integralTopForm_pontryaginFormAt_metric,
    positiveSpinorH1Dirac_index_eq_integralTopForm_curvature s, ← mul_assoc]
  congr 1
  field_simp
  ring

end Smoothability.SpinSpinCCompatibility
