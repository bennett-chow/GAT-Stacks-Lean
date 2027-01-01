import Continuation.DiracOriginalIntegral.FormComparison
import Continuation.DiracPontryagin.NativePontryagin

/-! The actual original Pontryagin values bundled in the original smooth-form carrier. -/
noncomputable section
open Bundle IndexTheory
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift
variable {M : Type} [TopologicalSpace M] [ChartedSpace Euclidean4 M]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ M] [T2Space M]
  (s : TangentSpinLift 𝓘(ℝ, Euclidean4) M)

/-- The original Pontryagin form of the original tangent metric, with its derived
smoothness, in the original differential-form carrier. -/
def pontryaginDifferentialForm : DifferentialGeometry.DifferentialForm 𝓘(ℝ, Euclidean4) M 4 :=
  ⟨fun x => pontryaginFormAt s.metric x,
    (TauCeti.isSmoothBundleForm_def ∞ _).mp s.isSmoothBundleForm_pontryaginFormAt_metric⟩

/-- Bundling smoothness changes no pointwise form. -/
@[simp]
theorem pontryaginDifferentialForm_apply (x : M) :
    s.pontryaginDifferentialForm x = pontryaginFormAt s.metric x := rfl

/-- The form-carrier equivalence preserves the entire original Pontryagin form. -/
@[simp]
theorem differentialFormEquivSmoothForm_pontryaginDifferentialForm :
    (DifferentialGeometry.differentialFormEquivSmoothForm 𝓘(ℝ, Euclidean4) M 4
      s.pontryaginDifferentialForm).1 = (fun x => pontryaginFormAt s.metric x) := rfl

end Smoothability.TangentSpinLift
