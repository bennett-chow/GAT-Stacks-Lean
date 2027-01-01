import Continuation.DeterminantCurvature.Tensor.Exterior.Cotangent
import Continuation.DeterminantCurvature.Donor.SmoothComplexTwoForm
import Continuation.DeterminantCurvature.Donor.SmoothRealOneForm

/-! Selected original source. Fixed revisions/ranges are recorded in
work/determinant-curvature-port/Exterior/source-provenance.json.
Main owns serial receiving compilation; proof adaptations preserve the original values. -/

noncomputable section
namespace IndexTheory.Index.SmoothDPlus4
open Bundle Set Filter DifferentialGeometry
open Spin4 Spin4.VariationWeitzenbock4 MetricComplexTwoForm4
open scoped Manifold ContDiff Topology
local notation "R4" => EuclideanSpace ℝ (Fin 4)
attribute [local instance] seminormedAddCommGroupTangentSpace
attribute [local instance] normedAddCommGroupTangentSpace
attribute [local instance] normedSpaceTangentSpace
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The pinned actual exterior derivative of the original smooth real covector. -/
def realExterior [BoundarylessManifold I M]
    (α : SmoothRealOneForm (I := I) (M := M)) : DifferentialForm I M 2 :=
  DifferentialForm.exteriorDerivative
    (DifferentialForm.ofCotangent (fun x => α x) α.contMDiff)
/-- Postcomposition of genuine tangent two-forms with a fixed scalar linear map.
Smoothness is proved in the actual alternating bundle. -/
def mapRealTwoForm (L : ℝ →L[ℝ] ℂ) (θ : DifferentialForm I M 2) :
    SmoothComplexTwoForm (I := I) (M := M) where
  toFun x := L.compContinuousAlternatingMap (θ x)
  contMDiff_toFun := by
    intro x
    let er := trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x
    let ec := trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℂ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℂ
        (Bundle.Trivial M ℂ)) x
    rw [Bundle.Trivialization.contMDiffAt_section_iff ec
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)]
    have hr := (Bundle.Trivialization.contMDiffAt_section_iff er
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)).mp (θ.contMDiff x)
    let A := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ R4 ℝ ℂ (Fin 2) L
    have h := A.contDiff.contMDiff.contMDiffAt.comp x hr
    apply h.congr_of_eventuallyEq
    filter_upwards [Filter.Eventually.of_forall (fun y : M => True.intro)] with y _
    dsimp only [er, ec, Function.comp_apply]
    rw [FiberBundle.trivializationAt_continuousAlternatingMap_apply,
      FiberBundle.trivializationAt_continuousAlternatingMap_apply]
    have hC : (trivializationAt ℂ (Bundle.Trivial M ℂ) x).continuousLinearMapAt ℝ y =
        ContinuousLinearMap.id ℝ ℂ :=
      Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℂ y
    have hR : (trivializationAt ℝ (Bundle.Trivial M ℝ) x).continuousLinearMapAt ℝ y =
        ContinuousLinearMap.id ℝ ℝ :=
      Bundle.Trivial.continuousLinearMapAt_trivialization ℝ M ℝ y
    simp only [ContinuousAlternatingMap.inCoordinates,hC,hR]
    ext v
    rfl

@[simp] theorem mapRealTwoForm_apply (L : ℝ →L[ℝ] ℂ)
    (θ : DifferentialForm I M 2) (x : M) (v : Fin 2 → TangentSpace I x) :
    mapRealTwoForm L θ x v = L (θ x v) := rfl

section Exterior
variable [BoundarylessManifold I M]
/-- Physical imaginary exterior derivative: i times d alpha, with no half factor. -/
def imaginaryExterior (α : SmoothRealOneForm (I := I) (M := M)) :
    SmoothComplexTwoForm (I := I) (M := M) :=
  mapRealTwoForm (Complex.I • Complex.ofRealCLM) (realExterior α)

theorem imaginaryExterior_apply (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (v : Fin 2 → TangentSpace I x) :
    imaginaryExterior α x v = Complex.I * (realExterior α x v : ℂ) := rfl

theorem imaginaryExterior_imaginary (α : SmoothRealOneForm (I := I) (M := M))
    (x : M) (v : Fin 2 → TangentSpace I x) :
    star (imaginaryExterior α x v) = -imaginaryExterior α x v := by
  rw [imaginaryExterior_apply]
  simp
/-- Actual chart derivative identity, with the original covector pulled into the
coordinate tangent frame before taking the ordinary exterior derivative. -/
theorem realExterior_chart (α : SmoothRealOneForm (I := I) (M := M))
    (c x : M) (hx : x ∈ (extChartAt I c).source) :
    (trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) c ⟨x, realExterior α x⟩).2 =
    extDeriv (fun y : R4 =>
      (trivializationAt (R4 [⋀^Fin 1]→L[ℝ] ℝ)
        (Bundle.continuousAlternatingMap ℝ (Fin 1) R4 (TangentSpace I) ℝ
          (Bundle.Trivial M ℝ)) c
        ⟨(extChartAt I c).symm y,
          DifferentialForm.ofCotangent (fun z => α z) α.contMDiff
            ((extChartAt I c).symm y)⟩).2) ((extChartAt I c) x) :=
  DifferentialForm.exteriorDerivative_localRepresentation _ hx
    (BoundarylessManifold.isInteriorPoint (I := I) (M := M) (x := x))
end Exterior

end IndexTheory.Index.SmoothDPlus4
end
