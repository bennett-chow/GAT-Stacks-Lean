/- Selected original source.
Provenance: work/determinant-curvature-port/Forms/source-provenance.json. -/
module

public import Continuation.DeterminantCurvature.Tensor.Exterior.DifferentialForm
public import Continuation.DeterminantCurvature.Donor.SmoothComplexTwoForm

/-! # Original smooth real-linear postcomposition of complex two-forms -/

@[expose] public section

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index.MetricComplexTwoForm4
open scoped Manifold ContDiff Topology
namespace IndexTheory.SpinCIndex.ProPublishedChernFormConsumer
local notation "R4" => EuclideanSpace ℝ (Fin 4)
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ R4 H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Fixed real-linear postcomposition in the actual alternating-form bundle. -/
def mapComplexTwoForm (L : ℂ →L[ℝ] ℝ) (θ : SmoothComplexTwoForm (I := I) (M := M)) :
    DifferentialForm I M 2 where
  toFun x := L.compContinuousAlternatingMap (θ x)
  contMDiff_toFun := by
    intro x
    let er := trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℝ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℝ
        (Bundle.Trivial M ℝ)) x
    let ec := trivializationAt (R4 [⋀^Fin 2]→L[ℝ] ℂ)
      (Bundle.continuousAlternatingMap ℝ (Fin 2) R4 (TangentSpace I) ℂ
        (Bundle.Trivial M ℂ)) x
    rw [Bundle.Trivialization.contMDiffAt_section_iff er
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)]
    have hr := (Bundle.Trivialization.contMDiffAt_section_iff ec
      (FiberBundle.mem_baseSet_trivializationAt _ _ x)).mp (θ.contMDiff x)
    let A := ContinuousLinearMap.compContinuousAlternatingMapCLM ℝ R4 ℂ ℝ (Fin 2) L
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

@[simp] theorem mapComplexTwoForm_apply (L : ℂ →L[ℝ] ℝ)
    (θ : SmoothComplexTwoForm (I := I) (M := M)) (x : M) (v : Fin 2 → TangentSpace I x) :
    mapComplexTwoForm L θ x v = L (θ x v) := rfl

end IndexTheory.SpinCIndex.ProPublishedChernFormConsumer
