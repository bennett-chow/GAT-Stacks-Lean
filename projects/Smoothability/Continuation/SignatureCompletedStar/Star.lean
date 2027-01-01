import Continuation.SignatureSpectralStar.Resolvent
import Mathlib.LinearAlgebra.Eigenspace.Basic

/-! Restriction of the genuine completed geometric Hodge star to resolvent eigenspaces. -/
noncomputable section
open DifferentialGeometry Module.End
open scoped Manifold ContDiff
namespace IndexTheory.Analysis
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [BoundarylessManifold I M]

/-- The ambient Hodge star restricts to an involution on each native resolvent eigenspace. -/
def metricHodgeStarResolventEigenspaceTwoForm (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (μ : ℝ) :
    eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ ≃ₗ[ℝ]
      eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ := by
  let S := metricHodgeStarTwoFormL2 g o
  let R := twoFormCurvatureShiftedResolvent g
  have h : ∀ u ∈ eigenspace R.toLinearMap μ, S u ∈ eigenspace R.toLinearMap μ := by
    intro u hu
    apply mem_eigenspace_iff.mpr
    change R (S u) = μ • S u
    have he : R u = μ • u := mem_eigenspace_iff.mp hu
    calc
      _ = S (R u) := (metricHodgeStarL2_shiftedResolvent g o u).symm
      _ = μ • S u := by rw [he, map_smul]
  let L := S.toLinearEquiv.toLinearMap.restrict h
  exact LinearEquiv.ofInvolutive L fun u =>
    Subtype.ext (metricHodgeStarTwoFormL2_apply_twice g o u)

/-- The restriction acts by the original completed star on the underlying L² vector. -/
@[simp] theorem metricHodgeStarResolventEigenspaceTwoForm_coe (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) (μ : ℝ)
    (u : eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ) :
    (metricHodgeStarResolventEigenspaceTwoForm g o μ u :
        (tensorL2AlternatingProjection g 2).range) =
      metricHodgeStarTwoFormL2 g o u := rfl

end IndexTheory.Analysis
