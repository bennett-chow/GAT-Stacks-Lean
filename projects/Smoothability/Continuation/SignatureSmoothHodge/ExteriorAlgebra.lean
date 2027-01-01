import Continuation.SignatureExteriorCovariant.ExteriorComparison
import TauCeti.Geometry.Manifold.DifferentialForm.Squared

/-! Linear structure and square-zero for the unchanged original exterior derivative. -/
noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry.DifferentialForm
variable {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
  {HM : Type*} [TopologicalSpace HM] {IM : ModelWithCorners ℝ EM HM}
  {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {k : ℕ}
private local instance (x : M) : NormedAddCommGroup (TangentSpace IM x) :=
  inferInstanceAs (NormedAddCommGroup EM)
private local instance (x : M) : NormedSpace ℝ (TangentSpace IM x) :=
  inferInstanceAs (NormedSpace ℝ EM)

theorem exteriorDerivative_add [BoundarylessManifold IM M] (α β : DifferentialForm IM M k) :
    exteriorDerivative (α + β) = exteriorDerivative α + exteriorDerivative β := by
  apply ContMDiffSection.ext
  intro x
  change exteriorDerivative (α + β) x = exteriorDerivative α x + exteriorDerivative β x
  rw [exteriorDerivative_eq_mextDeriv, exteriorDerivative_eq_mextDeriv,
    exteriorDerivative_eq_mextDeriv]
  apply TauCeti.mextDeriv_add
  · simpa using TauCeti.RoughForm.differentiableWithinAt_inChartAt (fun y => α y)
      (s := Set.univ) (x := x) α.mdifferentiableAt.mdifferentiableWithinAt
  · simpa using TauCeti.RoughForm.differentiableWithinAt_inChartAt (fun y => β y)
      (s := Set.univ) (x := x) β.mdifferentiableAt.mdifferentiableWithinAt

theorem exteriorDerivative_smul [BoundarylessManifold IM M] (c : ℝ)
    (α : DifferentialForm IM M k) :
    exteriorDerivative (c • α) = c • exteriorDerivative α := by
  apply ContMDiffSection.ext
  intro x
  change exteriorDerivative (c • α) x = c • exteriorDerivative α x
  rw [exteriorDerivative_eq_mextDeriv, exteriorDerivative_eq_mextDeriv]
  exact congrFun (TauCeti.mextDeriv_smul c (fun y => α y)) x

noncomputable def exteriorDerivativeLinearMap [BoundarylessManifold IM M] (k : ℕ) :
    DifferentialForm IM M k →ₗ[ℝ] DifferentialForm IM M (k + 1) :=
  { toFun := exteriorDerivative
    map_add' := exteriorDerivative_add
    map_smul' := exteriorDerivative_smul }

theorem exteriorDerivative_sq [BoundarylessManifold IM M] (α : DifferentialForm IM M k) :
    exteriorDerivative (exteriorDerivative α) = 0 := by
  apply ContMDiffSection.ext
  intro x
  change exteriorDerivative (exteriorDerivative α) x = 0
  rw [exteriorDerivative_eq_mextDeriv]
  have he : (fun y => exteriorDerivative α y) = TauCeti.mextDeriv (fun y => α y) :=
    funext (exteriorDerivative_eq_mextDeriv α)
  rw [he]
  have hα : TauCeti.IsSmoothBundleForm (I := IM) (F := ℝ) (V := Trivial M ℝ)
      2 (fun y => α y) := by
    rw [TauCeti.isSmoothBundleForm_def]
    exact α.contMDiff.of_le (by simp)
  exact congrFun (TauCeti.mextDeriv_mextDeriv (fun y => α y) hα) x

end DifferentialGeometry.DifferentialForm
