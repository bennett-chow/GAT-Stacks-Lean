import Continuation.SignatureCurvatureSections.CurvaturePointValues
import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.Curvature.Tensor

/-! Exact comparison of the original pointwise curvature with the same connection's tensor. -/

noncomputable section
open Bundle DifferentialGeometry.Tensor0SBundle DifferentialGeometry.Tensor.Multilinear
open scoped Manifold ContDiff
namespace DifferentialGeometry.Geometry.Curvature.CovariantDerivative
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
variable [T2Space M]

theorem riemannCurvatureAt_apply_curvatureTensor
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x : M) (α : Tensor0SSpace 1 I x) (X Y Z : TangentSpace I x) :
    let : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
      ⟨hcov isOpen_univ⟩
    riemannCurvatureAt cov hcov x α (vec3 X Y Z) =
      cotangentToDual α (cov.curvatureTensor x X Y Z) := by
  let : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
    ⟨hcov isOpen_univ⟩
  dsimp only
  obtain ⟨Xc, -, hXcx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) x X
  obtain ⟨Yc, -, hYcx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) x Y
  obtain ⟨Zc, -, hZcx⟩ :=
    exists_contMDiffSection_eventuallyEq_tangentConstAt (I := I) x Z
  rw [← hXcx, ← hYcx, ← hZcx,
    riemannCurvatureAt_apply_smooth cov hcov Xc Yc Zc α,
    cov.curvatureTensor_apply x Xc.contMDiff Yc.contMDiff Zc.contMDiff]
  rfl

theorem riemannCurvature04At_apply_curvatureTensor
    (g : SmoothRiemannianMetric I M)
    (cov : CovariantDerivative I E (TangentSpace I : M → Type _))
    (hcov : CovariantDerivative.ContMDiffCovariantDerivativeLocally cov ∞)
    (x : M) (X Y Z W : TangentSpace I x) :
    letI : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
      ⟨hcov isOpen_univ⟩
    riemannCurvature04At g cov hcov x (vec4 X Y Z W) =
      g.inner x W (cov.curvatureTensor x X Y Z) := by
  let : _root_.CovariantDerivative.ContMDiffCovariantDerivative cov ∞ :=
    ⟨hcov isOpen_univ⟩
  rw [riemannCurvature04At_eq_lower_riemannCurvatureAt,
    riemannCurvatureAt_apply_curvatureTensor, cotangentToDual_dualToCotangent]
  rfl

end DifferentialGeometry.Geometry.Curvature.CovariantDerivative
