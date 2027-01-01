import Continuation.DiracOriginalIntegral.IntegralComparison
import Continuation.SignatureSupportedPeriod.Local
import TauCeti.Geometry.Manifold.DifferentialForm.Integration.Pullback

/-! Original metric top-form integrals supported in one preferred chart. -/
noncomputable section
open Bundle MeasureTheory Set Manifold DifferentialGeometry DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff
namespace IndexTheory.DeRham
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {n : ℕ}

/-- Orientation signs in the given chart, computed relative to the supplied ordered basis. -/
def basisChartOrientationLift (o : ManifoldOrientation I M n) (b : Module.Basis (Fin n) ℝ E) :
    TauCeti.Manifold.OrientationLift I M (Fin n) :=
  TauCeti.Manifold.OrientationLift.ofVectorBundleOrientation b.orientation
    (by simpa only [Fintype.card_fin] using o.dimension_eq.symm) o.toVectorBundleOrientation

theorem basisChartOrientationLift_represents (o : ManifoldOrientation I M n)
    (b : Module.Basis (Fin n) ℝ E) :
    TauCeti.Manifold.Orientation.mk (basisChartOrientationLift o b) =
      ManifoldOrientation.equivOrientation o := by
  apply TauCeti.Manifold.Orientation.ext
  intro x
  exact (TauCeti.Manifold.Orientation.orientationAt_ofVectorBundleOrientation _ _ _ x).trans
    (ManifoldOrientation.equivOrientation_apply_orientationAt o x).symm

variable [Nontrivial E] [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

/-- Computing the original geometric integral in a preferred chart on the actual support,
with the actual oriented chart coefficient and the original basis Haar measure. -/
theorem integralTopForm_eq_preferredChart (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M n) (α : DifferentialForm I M n) (b : Module.Basis (Fin n) ℝ E)
    (p : M) (hs : formTSupport α ⊆ (extChartAt I p).source) :
    let l := basisChartOrientationLift o b
    let φ := (differentialFormEquivSmoothForm I M n α).1
    integralTopForm g o α = (Orientation.signBasis l.modelOrientation b : ℝ) *
      ∫ y in (extChartAt I p).target, (l.signAt p ((extChartAt I p).symm y) : ℝ) *
        TauCeti.mpullback 𝓘(ℝ, E) I (extChartAt I p).symm φ y b ∂b.addHaar := by
  let l := basisChartOrientationLift o b
  let φ := differentialFormEquivSmoothForm I M n α
  have hi := φ.isSmoothForm.integrableTopForm (isClosed_tsupport _).isCompact b
  have hs' : tsupport (α := E [⋀^Fin n]→L[ℝ] ℝ) φ.1 ⊆ (extChartAt I p).source := hs
  rw [integralTopForm_eq_intrinsic, ← basisChartOrientationLift_represents o b]
  exact (TauCeti.integralTopForm_eq_chartIntegral l φ.1 hi p hs').trans
    (l.chartIntegral_eq_integral_mpullback φ.1 b p)

end IndexTheory.DeRham
