import Continuation.DiracCurvatureSmooth.NativeSmooth
import Continuation.DiracCurvatureDeRham.Integration

/-! The de Rham class of the exact original tangent curvature trace four-form. -/
noncomputable section
open scoped Manifold ContDiff
namespace Smoothability.TangentSpinLift

variable {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ F H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] (s : TangentSpinLift I M)

private theorem curvature_mem_closedForms :
    s.tangentCurvatureTraceSmoothFourForm ∈ TauCeti.closedForms I M 4 :=
  (TauCeti.mem_closedForms I _).mpr
    ((TauCeti.SmoothForm.isClosed_def _).mp s.tangentCurvatureTraceSmoothFourForm_isClosed)

/-- The class of the original trace of tangent curvature wedged with itself in the
established de Rham cohomology. No integral or signature identity defines this class. -/
def tangentCurvatureTraceDeRhamClass : TauCeti.deRhamCohomology I M 4 :=
  TauCeti.deRhamCohomology.mk I 4
    ⟨s.tangentCurvatureTraceSmoothFourForm, curvature_mem_closedForms s⟩

/-- The native curvature class is represented by precisely the original smooth curvature
trace wedge, for every proof of closedness of that same form. -/
theorem tangentCurvatureTraceDeRhamClass_eq_mk
    (h : s.tangentCurvatureTraceSmoothFourForm ∈ TauCeti.closedForms I M 4) :
    s.tangentCurvatureTraceDeRhamClass = TauCeti.deRhamCohomology.mk I 4
      ⟨s.tangentCurvatureTraceSmoothFourForm, h⟩ := rfl

/-- Vanishing of the original curvature class means exactness of that actual smooth form. -/
theorem tangentCurvatureTraceDeRhamClass_eq_zero_iff :
    s.tangentCurvatureTraceDeRhamClass = 0 ↔
      s.tangentCurvatureTraceSmoothFourForm ∈ TauCeti.exactForms I M 4 :=
  TauCeti.deRhamCohomology.mk_eq_zero_iff I 4 _

/-- The actual cohomological integral of the original curvature class evaluates to the
actual oriented integral of its original curvature four-form. -/
theorem integralₗ_tangentCurvatureTraceDeRhamClass
    [CompactSpace M] [BoundarylessManifold I M] :
    let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
    ∀ o : TauCeti.Manifold.Orientation I M (Fin 4),
      TauCeti.deRhamCohomology.integralₗ o s.tangentCurvatureTraceDeRhamClass =
        TauCeti.integralTopForm o (fun x => s.tangentCurvatureTraceFourForm x) := by
  let _ : FiniteDimensional ℝ F := .of_finrank_pos (by rw [s.modelRank]; decide)
  intro _ o
  rw [tangentCurvatureTraceDeRhamClass, TauCeti.deRhamCohomology.integralₗ_mk,
    tangentCurvatureTraceSmoothFourForm_toRoughForm]

end Smoothability.TangentSpinLift
