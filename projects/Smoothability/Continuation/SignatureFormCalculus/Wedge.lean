import Continuation.DiracOriginalIntegral.FormComparison
import Continuation.SignatureTwoFormCoordinates.WedgeComparison
import TauCeti.Geometry.Manifold.DifferentialForm.Wedge.Smooth.Basic

/-! The original bundled exterior product with its original quotient-shuffle values. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {k l : ℕ}

private local instance (x : M) : NormedAddCommGroup (TangentSpace I x) :=
  inferInstanceAs (NormedAddCommGroup E)
private local instance (x : M) : NormedSpace ℝ (TangentSpace I x) :=
  inferInstanceAs (NormedSpace ℝ E)

private theorem wedgeValues (α : DifferentialForm I M k) (β : DifferentialForm I M l) :
    (fun x => ContinuousAlternatingMap.wedgeProduct (α x) (β x) (ContinuousLinearMap.mul ℝ ℝ)) =
      TauCeti.RoughForm.wedge (I := I) (fun y => α y) (fun y => β y) := by
  funext x
  exact ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge _ _ _

/-- The exterior product of smooth real-valued differential forms. -/
def wedge (α : DifferentialForm I M k) (β : DifferentialForm I M l) :
    DifferentialForm I M (k + l) :=
  ⟨fun x => ContinuousAlternatingMap.wedgeProduct (α x) (β x) (ContinuousLinearMap.mul ℝ ℝ), by
    have h := (TauCeti.SmoothForm.wedge (differentialFormEquivSmoothForm I M k α)
      (differentialFormEquivSmoothForm I M l β)).contMDiff
    exact h.congr fun x => congrArg (TotalSpace.mk' (E [⋀^Fin (k+l)]→L[ℝ] ℝ) x)
      (congrFun (wedgeValues α β) x)⟩

scoped notation:70 α " ∧ " β => DifferentialGeometry.DifferentialForm.wedge α β

@[simp] theorem wedge_apply (α : DifferentialForm I M k) (β : DifferentialForm I M l) (x : M) :
    wedge α β x = ContinuousAlternatingMap.wedgeProduct (α x) (β x)
      (ContinuousLinearMap.mul ℝ ℝ) := rfl

/-- The pointwise comparison preserves the full underlying rough differential form. -/
theorem coe_wedge_eq_roughForm_wedge (α : DifferentialForm I M k) (β : DifferentialForm I M l) :
    (fun x => wedge α β x) = TauCeti.RoughForm.wedge (I := I) (fun y => α y) (fun y => β y) :=
  wedgeValues α β

/-- Scalar multiplication in the right argument of the original exterior product. -/
theorem wedge_smul (α : DifferentialForm I M k) (c : ℝ) (β : DifferentialForm I M l) :
    wedge α (c • β) = c • wedge α β := by
  apply ContMDiffSection.ext
  intro x
  change ContinuousAlternatingMap.wedgeProduct (α x) (c • β x) (ContinuousLinearMap.mul ℝ ℝ) =
    c • ContinuousAlternatingMap.wedgeProduct (α x) (β x) (ContinuousLinearMap.mul ℝ ℝ)
  let a : TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ := α x
  let b : TangentSpace I x [⋀^Fin l]→L[ℝ] ℝ := β x
  let μ := ContinuousLinearMap.mul ℝ ℝ
  exact (ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge a (c • b) μ).trans
    ((ContinuousAlternatingMap.pairedWedge_smul_right μ μ.continuous₂ c a b).trans
      (congrArg (c • ·) (ContinuousAlternatingMap.wedgeProduct_eq_pairedWedge a b μ).symm))

end DifferentialGeometry.DifferentialForm
