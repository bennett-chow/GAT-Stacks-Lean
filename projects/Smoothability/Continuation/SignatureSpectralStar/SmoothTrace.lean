import Continuation.SignatureSmoothHodge.Laplacian
import Continuation.SignatureSpectralStar.Cancellation
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Original Hodge symmetry on its native two-form carrier. -/
noncomputable section
open Manifold DifferentialGeometry
open DifferentialGeometry.DifferentialForm
open scoped Manifold ContDiff

namespace IndexTheory

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]

private def exactPart (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : Module.End ℝ (DifferentialForm I M 2) :=
  (exteriorDerivativeLinearMap (IM := I) (M := M) 1).comp (metricCodifferentialTwoForm g o)

private def coexactPart (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : Module.End ℝ (DifferentialForm I M 2) :=
  (metricCodifferentialThreeForm g o).comp (exteriorDerivativeLinearMap (IM := I) (M := M) 2)

private theorem exactPart_coexactPart (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : exactPart g o * coexactPart g o = 0 := by
  apply LinearMap.ext
  intro α
  change exteriorDerivative (metricCodifferentialTwoForm g o
    (metricCodifferentialThreeForm g o (exteriorDerivative α))) = 0
  rw [metricCodifferentialTwoForm_threeForm]
  exact (exteriorDerivativeLinearMap 1).map_zero

private theorem coexactPart_exactPart (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) : coexactPart g o * exactPart g o = 0 := by
  apply LinearMap.ext
  intro α
  change metricCodifferentialThreeForm g o
    (exteriorDerivative (exteriorDerivative (metricCodifferentialTwoForm g o α))) = 0
  rw [exteriorDerivative_sq, map_zero]

private theorem exactPart_commute (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    metricHodgeLaplacianTwoForm g o * exactPart g o =
      exactPart g o * metricHodgeLaplacianTwoForm g o := by
  change (exactPart g o + coexactPart g o) * exactPart g o =
    exactPart g o * (exactPart g o + coexactPart g o)
  rw [add_mul, mul_add, exactPart_coexactPart, coexactPart_exactPart, add_zero]

private theorem coexactPart_commute (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    metricHodgeLaplacianTwoForm g o * coexactPart g o =
      coexactPart g o * metricHodgeLaplacianTwoForm g o := by
  change (exactPart g o + coexactPart g o) * coexactPart g o =
    coexactPart g o * (exactPart g o + coexactPart g o)
  rw [add_mul, mul_add, exactPart_coexactPart, coexactPart_exactPart, zero_add]

private theorem hodgeStar_exactPart (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    (metricHodgeStarTwoForm g o).toLinearMap * exactPart g o =
      coexactPart g o * (metricHodgeStarTwoForm g o).toLinearMap := by
  apply LinearMap.ext
  intro α
  change metricHodgeStarTwoForm g o
      (exteriorDerivative (metricCodifferentialTwoForm g o α)) =
    metricCodifferentialThreeForm g o
      (exteriorDerivative (metricHodgeStarTwoForm g o α))
  rw [← metricHodgeStarOneForm_codifferential, metricCodifferentialThreeForm_hodgeStar]

/-- Hodge star restricts to a linear involution on each eigenspace of the
actual differential Hodge Laplacian on smooth two-forms. -/
def metricHodgeStarEigenspaceTwoForm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (μ : ℝ) :
    Module.End.eigenspace (metricHodgeLaplacianTwoForm g o) μ ≃ₗ[ℝ]
      Module.End.eigenspace (metricHodgeLaplacianTwoForm g o) μ := by
  let S : Module.End ℝ (Module.End.eigenspace (metricHodgeLaplacianTwoForm g o) μ) :=
    ((metricHodgeStarTwoForm g o).toLinearMap.comp
      (Module.End.eigenspace (metricHodgeLaplacianTwoForm g o) μ).subtype).codRestrict _
      (fun α => by
        rw [Module.End.mem_eigenspace_iff]
        change metricHodgeLaplacianTwoForm g o (metricHodgeStarTwoForm g o α) = _
        rw [metricHodgeLaplacianTwoForm_hodgeStar,
          Module.End.mem_eigenspace_iff.mp α.property, map_smul]
        rfl)
  exact LinearEquiv.ofInvolutive S (fun α =>
    Subtype.ext (metricHodgeStarTwoForm_apply_twice g o α))

@[simp] theorem metricHodgeStarEigenspaceTwoForm_coe
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (μ : ℝ)
    (α : Module.End.eigenspace (metricHodgeLaplacianTwoForm g o) μ) :
    (metricHodgeStarEigenspaceTwoForm g o μ α : DifferentialForm I M 2) =
      metricHodgeStarTwoForm g o α := rfl

@[simp] theorem metricHodgeStarEigenspaceTwoForm_apply_twice
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (μ : ℝ)
    (α : Module.End.eigenspace (metricHodgeLaplacianTwoForm g o) μ) :
    metricHodgeStarEigenspaceTwoForm g o μ (metricHodgeStarEigenspaceTwoForm g o μ α) = α :=
  Subtype.ext (metricHodgeStarTwoForm_apply_twice g o α)

@[simp] theorem metricHodgeStarEigenspaceTwoForm_symm
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (μ : ℝ) :
    (metricHodgeStarEigenspaceTwoForm g o μ).symm = metricHodgeStarEigenspaceTwoForm g o μ := by
  ext α
  rfl

private def exactPartEigenspace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (μ : ℝ) :
    Module.End ℝ (Module.End.eigenspace (metricHodgeLaplacianTwoForm g o) μ) :=
  (exactPart g o).restrict (fun α hα => by
    rw [Module.End.mem_eigenspace_iff] at hα ⊢
    have h := LinearMap.congr_fun (exactPart_commute g o) α
    change metricHodgeLaplacianTwoForm g o (exactPart g o α) =
      exactPart g o (metricHodgeLaplacianTwoForm g o α) at h
    rw [h, hα, map_smul])

private def coexactPartEigenspace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) (μ : ℝ) :
    Module.End ℝ (Module.End.eigenspace (metricHodgeLaplacianTwoForm g o) μ) :=
  (coexactPart g o).restrict (fun α hα => by
    rw [Module.End.mem_eigenspace_iff] at hα ⊢
    have h := LinearMap.congr_fun (coexactPart_commute g o) α
    change metricHodgeLaplacianTwoForm g o (coexactPart g o α) =
      coexactPart g o (metricHodgeLaplacianTwoForm g o α) at h
    rw [h, hα, map_smul])

/-- The metric Hodge star has zero algebraic trace on every nonzero eigenspace.
The signature application uses the separately proved finite-dimensionality of
these eigenspaces on compact manifolds. -/
theorem metricHodgeStarEigenspaceTwoForm_trace_eq_zero
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4)
    (μ : ℝ) (hμ : μ ≠ 0) :
    LinearMap.trace ℝ (Module.End.eigenspace (metricHodgeLaplacianTwoForm g o) μ)
      (metricHodgeStarEigenspaceTwoForm g o μ).toLinearMap = 0 := by
  apply LinearMap.trace_eq_zero_of_exchange_complementary
    (metricHodgeStarEigenspaceTwoForm g o μ).toLinearMap
    (exactPartEigenspace g o μ) (coexactPartEigenspace g o μ) μ hμ
  · apply LinearMap.ext
    intro α
    apply Subtype.ext
    exact LinearMap.congr_fun (exactPart_coexactPart g o) (α : DifferentialForm I M 2)
  · apply LinearMap.ext
    intro α
    apply Subtype.ext
    exact Module.End.mem_eigenspace_iff.mp α.property
  · apply LinearMap.ext
    intro α
    apply Subtype.ext
    exact LinearMap.congr_fun (hodgeStar_exactPart g o) (α : DifferentialForm I M 2)

end IndexTheory
