import Continuation.DeterminantCurvature.Donor.SmoothExterior
import Continuation.DeterminantComparison.Tensor.Exterior.Basic

/-! Original linearity of the actual smooth exterior derivative on real one-forms. -/

noncomputable section
open Bundle DifferentialGeometry
open IndexTheory.Index.Spin4 IndexTheory.Index.Spin4.VariationWeitzenbock4
open scoped Manifold ContDiff
namespace IndexTheory.Index.SmoothDPlus4
variable {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 4)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [BoundarylessManifold I M]

theorem realExterior_add (α β : SmoothRealOneForm (I := I) (M := M)) :
    realExterior (α + β) = realExterior α + realExterior β := by
  have h : DifferentialForm.ofCotangent (fun x => (α + β) x) (α + β).contMDiff =
      DifferentialForm.ofCotangent (fun x => α x) α.contMDiff +
      DifferentialForm.ofCotangent (fun x => β x) β.contMDiff := by
    ext x v
    rfl
  exact (congrArg DifferentialForm.exteriorDerivative h).trans
    (DifferentialForm.exteriorDerivative_add _ _)

theorem realExterior_smul (r : ℝ) (α : SmoothRealOneForm (I := I) (M := M)) :
    realExterior (r • α) = r • realExterior α := by
  have h : DifferentialForm.ofCotangent (fun x => (r • α) x) (r • α).contMDiff =
      r • DifferentialForm.ofCotangent (fun x => α x) α.contMDiff := by
    ext x v
    rfl
  exact (congrArg DifferentialForm.exteriorDerivative h).trans
    (DifferentialForm.exteriorDerivative_smul _ _)

end IndexTheory.Index.SmoothDPlus4
