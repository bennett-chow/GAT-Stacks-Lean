import Continuation.SignatureHarmonicSurjectivity.Kernel
import Continuation.SignatureCompletedStar.HeatBlock

/-! The exceptional resolvent eigenspace contributes the original signed intersection number. -/
noncomputable section
open DifferentialGeometry Manifold Module.End IndexTheory IndexTheory.Analysis
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff

namespace IndexTheory.Analysis

variable {ι : Type*} [Fintype ι]
local notation "Eucl[" t "]" => EuclideanSpace ℝ t
variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ Eucl[ι] H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [CompactSpace M] [T2Space M] [BoundarylessManifold I M]

omit [CompactSpace M] [T2Space M] in
private theorem star_zero_eigenspace_trace
    (g : SmoothRiemannianMetric I M) (o : ManifoldOrientation I M 4) :
    LinearMap.trace ℝ (eigenspace (metricHodgeLaplacianTwoForm g o) 0)
      (metricHodgeStarEigenspaceTwoForm g o 0).toLinearMap =
    LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
  let e := LinearEquiv.ofEq _ _ (eigenspace_zero (metricHodgeLaplacianTwoForm g o))
  have he : e.conj (metricHodgeStarEigenspaceTwoForm g o 0).toLinearMap =
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
    apply LinearMap.ext
    intro α
    apply Subtype.ext
    rfl
  exact (LinearMap.trace_conj' (metricHodgeStarEigenspaceTwoForm g o 0).toLinearMap e).symm.trans
    (congrArg (LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker) he)

private theorem resolvent_zero_rate_trace (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) {μ : ℝ} (hμ : μ ≠ 0)
    (hrate : μ⁻¹ - (‖alternatingL2TwoFormCurvaturePotential g‖ + 1) = 0) :
    LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)
      (metricHodgeStarResolventEigenspaceTwoForm g o μ).toLinearMap =
    LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
  let tr := fun r : ℝ => LinearMap.trace ℝ (eigenspace (metricHodgeLaplacianTwoForm g o) r)
    (metricHodgeStarEigenspaceTwoForm g o r).toLinearMap
  exact (metricHodgeStarResolventEigenspaceTwoForm_trace g o hμ).trans
    ((congrArg tr hrate).trans (star_zero_eigenspace_trace g o))

/-- At the exceptional parameter the completed trace equals the actual geometric harmonic trace. -/
theorem reciprocalShiftStar_trace_eq_harmonic (g : SmoothRiemannianMetric I M)
    (o : ManifoldOrientation I M 4) :
    let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
    LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap c⁻¹)
      (metricHodgeStarResolventEigenspaceTwoForm g o c⁻¹).toLinearMap =
    LinearMap.trace ℝ (metricHodgeLaplacianTwoForm g o).ker
      (metricHodgeStarHarmonicTwoForm g o).toLinearMap := by
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  have hc : 0 < c := add_pos_of_nonneg_of_pos
    (norm_nonneg (alternatingL2TwoFormCurvaturePotential g)) zero_lt_one
  have hrate : (c⁻¹)⁻¹ - c = 0 := by rw [inv_inv, sub_self]
  exact resolvent_zero_rate_trace g o (inv_ne_zero hc.ne') hrate

end IndexTheory.Analysis

namespace Smoothability
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]

/-- At the reciprocal of the actual Hodge shift, the completed resolvent eigenspace
contributes exactly the tangent-oriented intersection signature to the star trace. -/
theorem intersectionSignature_eq_reciprocalShiftStar_trace
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4) :
    let μ := (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹
    (intersectionSignature (tangentOrientedIntegralClass o)
      (tangentOrientedIntegralClass_isFundamental o) : ℝ) =
      LinearMap.trace ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ)
        (metricHodgeStarResolventEigenspaceTwoForm g o μ).toLinearMap := by
  exact (intersectionSignature_eq_harmonicHodgeStar_trace g o).trans
    (reciprocalShiftStar_trace_eq_harmonic g o).symm

/-- The finite sum of the original starred heat diagonal entries on the zero-rate eigenspace
equals the integral signature, for every orthonormal basis and every nonnegative time. -/
theorem sum_star_twoFormHeatSemigroup_zero_rate_eq_signature
    (g : SmoothRiemannianMetric I₄ M) (o : ManifoldOrientation I₄ M 4)
    {κ : Type*} [Fintype κ] (b : OrthonormalBasis κ ℝ
      (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹)) (t : ℝ) (ht : 0 ≤ t) :
    ∑ j, inner ℝ ((b j : eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹) :
          (tensorL2AlternatingProjection g 2).range)
      (metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b j))) =
      (intersectionSignature (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o) : ℝ) := by
  let μ := (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹
  let S := metricHodgeStarResolventEigenspaceTwoForm g o μ
  have heat (j : κ) : twoFormHeatSemigroup g o t (b j) = b j := by
    simpa only [inv_inv, sub_self, neg_zero, zero_mul, Real.exp_zero, one_smul] using
      twoFormHeatSemigroup_apply_resolvent_eigenspace g o
        (‖alternatingL2TwoFormCurvaturePotential g‖ + 1)⁻¹ (b j) t ht
  calc
    _ = ∑ j, inner ℝ (b j) (S.toLinearMap (b j)) := Finset.sum_congr rfl fun j _ => by
      let v : (tensorL2AlternatingProjection g 2).range := b j
      exact (congrArg (fun z => inner ℝ v (metricHodgeStarTwoFormL2 g o z)) (heat j)).trans
        (congrArg (inner ℝ v) (metricHodgeStarResolventEigenspaceTwoForm_coe g o μ (b j)).symm)
    _ = LinearMap.trace ℝ _ S.toLinearMap := sum_inner_star_resolvent_eigenspace g o μ b
    _ = _ := (intersectionSignature_eq_reciprocalShiftStar_trace g o).symm

end Smoothability
