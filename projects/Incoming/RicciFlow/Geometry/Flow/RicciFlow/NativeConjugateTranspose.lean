/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeDirichletEndpoint

/-! # Transposing a uniform square approximation -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow
variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The sign of the discrepancy is tested by bounded continuous approximations.
The final density remains fixed when the test varies. -/
def nativeTransposeErrorContract (μ : Measure X) : Prop :=
  ∀ (ν : Measure X) (δ : ℝ) (h : Lp ℝ 2 ν) (k l : Lp ℝ 2 μ), 0 ≤ δ →
    (∀ f : X →ᵇ ℝ, ‖f‖ ≤ 1 → ∃ u v : Lp ℝ 2 ν,
      (∫ x, (u x - v x) ^ 2 ∂ν) ≤ δ ^ 2 ∧
      (∫ x, k x * f x ∂μ) = (∫ x, u x * h x ∂ν) ∧
      (∫ x, l x * f x ∂μ) = (∫ x, v x * h x ∂ν)) →
    (∫ x, |k x - l x| ∂μ) ≤ δ * ‖h‖


open private clipHeat clip_test sign_pair from RicciFlow.Geometry.Flow.RicciFlow.NativeRowDifference
open private testMap test_inner test_dense from RicciFlow.Geometry.Flow.RicciFlow.NativePhysicalRow
open private real_l2_pair from RicciFlow.Geometry.Flow.RicciFlow.NativePositiveForwardOperator
open private path_distance from RicciFlow.Geometry.Flow.RicciFlow.NativeHeatReferenceLimit

variable [NormalSpace X]

/-- Use the Hilbert estimate on the final measure and approximate the clipped
sign on the initial measure. No positivity of either source is needed. -/
theorem native_transpose_error (μ : Measure X) [IsFiniteMeasure μ] [μ.WeaklyRegular] :
    nativeTransposeErrorContract μ := by
  intro ν δ h k l hd hp
  obtain ⟨v, hv⟩ := sign_pair k l
  rw [← hv]
  have hc : Continuous (clipHeat (μ := μ)) :=
    (continuous_id.sup continuous_const).inf continuous_const
  refine (test_dense μ).induction_on v
    (p := fun w => ⟪k - l, clipHeat w⟫_ℝ ≤ δ * ‖h‖)
    (isClosed_le (continuous_const.inner hc) continuous_const) ?_
  intro f
  obtain ⟨g, hg, he⟩ := clip_test (μ := μ) f
  obtain ⟨u, w, hsq, hk, hl⟩ := hp g hg
  have hu : (u : X → ℝ) =ᵐ[ν] u := EventuallyEq.rfl
  have hw : (w : X → ℝ) =ᵐ[ν] w := EventuallyEq.rfl
  rw [← path_distance hu hw, dist_eq_norm] at hsq
  have hle : ‖u - w‖ ≤ δ :=
    (le_abs_self _).trans (abs_le_of_sq_le_sq hsq hd)
  rw [he, inner_sub_left, test_inner, test_inner, hk, hl, ← real_l2_pair,
    ← real_l2_pair, ← inner_sub_left]
  exact (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))

end DifferentialGeometry.PDE.RicciFlow
end
