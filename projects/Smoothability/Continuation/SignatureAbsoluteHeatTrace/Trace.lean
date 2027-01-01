import Continuation.SignatureCompletedStar.Grouped
import Continuation.SignatureNativeHeatSummability.Summability

/-! Absolute convergence and the signed trace of the original positive-time two-form heat flow. -/
noncomputable section
open DifferentialGeometry Manifold Module.End IndexTheory IndexTheory.Analysis
open IndexTheory.Donaldson IndexTheory.SpinCIndex
open IndexTheory.SpinCIndex.IntegralTangentChartOrientation4
open scoped Manifold ContDiff

namespace Smoothability
local notation "I₄" => 𝓘(ℝ, Model4)
variable {M : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace Model4 M] [IsManifold I₄ ∞ M] [SimplyConnectedSpace M]

private theorem abs_diagonal_le_weight {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    (v : X) (hv : ‖v‖ = 1) (S : X ≃ₗᵢ[ℝ] X) (z : X) (w : ℝ) (hw : 0 ≤ w) (hz : z = w • v) :
    ‖inner ℝ v (S z)‖ ≤ w := by
  calc
    _ ≤ ‖v‖ * ‖S z‖ := norm_inner_le_norm _ _
    _ = w := by
      rw [S.norm_map, hz, norm_smul, hv, one_mul, mul_one, Real.norm_eq_abs, abs_of_nonneg hw]

/-- At each positive time the signed diagonal series in the actual native Hilbert eigenbasis
converges absolutely and unconditionally to the signed integral intersection signature.
The sum runs over individual modes including their multiplicities. -/
theorem hasSum_starHeat_native_eigenbasis (g : SmoothRiemannianMetric I₄ M)
    (o : ManifoldOrientation I₄ M 4) {t : ℝ} (ht : 0 < t) :
    let b := twoFormCurvatureShiftedResolventEigenbasis g
    let D := fun i => inner ℝ (b i)
      (metricHodgeStarTwoFormL2 g o (twoFormHeatSemigroup g o t (b i)))
    And (Summable (fun i => ‖D i‖)) (HasSum D
      (intersectionSignature (tangentOrientedIntegralClass o)
        (tangentOrientedIntegralClass_isFundamental o) : ℝ)) := by
  let mode := Σ μ : Eigenvalues (twoFormCurvatureShiftedResolvent g).toLinearMap,
    Fin (Module.finrank ℝ (eigenspace (twoFormCurvatureShiftedResolvent g).toLinearMap μ))
  let b := twoFormCurvatureShiftedResolventEigenbasis g
  let H := twoFormHeatSemigroup g o t
  let S := metricHodgeStarTwoFormL2 g o
  let d := fun i : mode => inner ℝ (b i) (S (H (b i)))
  let c := ‖alternatingL2TwoFormCurvaturePotential g‖ + 1
  let w := fun i : mode => Real.exp (-((i.1 : ℝ)⁻¹ - c) * t)
  have hweights : Summable w := summable_twoFormHeat_weights g o ht
  have hbound (i : mode) : ‖d i‖ ≤ w i := by
    have hmode : H (b i) = w i • b i := twoFormHeatSemigroup_apply_basis g o ht.le i
    exact abs_diagonal_le_weight (b i) (b.orthonormal.norm_eq_one i) S (H (b i)) (w i)
      (Real.exp_nonneg _) hmode
  have hsum : Summable d := Summable.of_norm_bounded hweights hbound
  change And (Summable (fun i => ‖d i‖)) (HasSum d _)
  refine ⟨hsum.norm, ?_⟩
  have hblocks := hasSum_starHeat_native_eigenbasis_blocks g o t ht.le
  have htotal : ∑' i, d i = (intersectionSignature (tangentOrientedIntegralClass o)
      (tangentOrientedIntegralClass_isFundamental o) : ℝ) := by
    rw [hsum.tsum_sigma]
    simpa only [tsum_fintype, d, b, H, S] using hblocks.tsum_eq
  exact htotal ▸ hsum.hasSum

end Smoothability
