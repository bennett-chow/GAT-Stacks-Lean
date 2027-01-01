import Continuation.DiracCurvatureIntegral.NativeIntegral
import Continuation.DiracCurvatureIndex.All

/-! The original chiral Dirac index as the intrinsic integral of its curvature form. -/
noncomputable section
open Bundle MeasureTheory
open scoped Manifold ContDiff
namespace Smoothability.SpinSpinCCompatibility
variable {H : Type} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H} [I.Boundaryless]
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [Nonempty M] (s : TangentSpinLift I M)

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The original positive chiral Dirac index is the intrinsic oriented integral
of the genuine tangent-curvature trace wedge, with its established normalization. -/
theorem positiveSpinorH1Dirac_index_eq_integralTopForm_curvature :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (1 / (192 * Real.pi ^ 2)) *
        TauCeti.integralTopForm s.topFormOrientation
          (fun x => s.tangentCurvatureTraceFourForm x) := by
  rw [s.integralTopForm_tangentCurvatureTraceFourForm]
  exact positiveSpinorH1Dirac_index_eq_curvature_integral (s := s)

/-- The original Dirac index is the actual de Rham evaluation of the original
curvature class. This does not define a Pontryagin class or a signature by the index. -/
theorem positiveSpinorH1Dirac_index_eq_deRham_integral_curvature :
    (s.positiveSpinorH1Dirac.toLinearMap.index : ℝ) =
      (1 / (192 * Real.pi ^ 2)) *
        TauCeti.deRhamCohomology.integralₗ s.topFormOrientation
          s.tangentCurvatureTraceDeRhamClass := by
  rw [s.integralₗ_tangentCurvatureTraceDeRhamClass]
  exact positiveSpinorH1Dirac_index_eq_integralTopForm_curvature s

end Smoothability.SpinSpinCCompatibility
