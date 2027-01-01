/-
Copyright (c) 2026 Ricci Flow Stacks Project contributors. All rights reserved.
No license is granted by this file.
Authors: Ricci Flow Stacks Project contributors
-/
import DifferentialGeometry.Geometry.Flow.RicciFlow.Preservation.RicciPinching

/-! # A fixed Ricci lower bound throughout a three-dimensional flow -/

open Bundle Filter Set
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.Geometry.Connection
open DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff Topology

namespace DifferentialGeometry.PDE.RicciFlow

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [CompleteSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [SigmaCompactSpace M]
  [VectorBundle ℝ E (TangentSpace I : M → Type _)]
  [ContMDiffVectorBundle (∞ : WithTop ℕ∞) E (TangentSpace I : M → Type _) I]

/-- A lower bound on the actual Ricci quadratic form persists on a closed
three-dimensional Ricci flow. Passing to the limit in smaller pinching constants includes
the trace endpoint ε = 1/3 when the initial scalar curvature is nonnegative. -/
theorem ricci_lower_bound_on_closed_flow
    {D : RealTimeInterval} {S : SolutionOn (I := I) (M := M) D} (hS : IsSmoothSolutionOn S)
    {T ε : ℝ} (hT : 0 ≤ T) (hε : ε ≤ 1 / 3)
    (hdim : ∀ x : M, Module.finrank ℝ (TangentSpace I x) = 3)
    (hslab : Icc 0 T ⊆ D.carrier) (hregular : Ioc 0 T ⊆ D.regular)
    (hscalar : ∀ x : M, 0 ≤ S.scalar 0 x)
    (hinit : ∀ (x : M) (z : TangentSpace I x),
      ε * S.scalar 0 x * (S.base.metric 0).inner x z z ≤ ricciTensor (S.base.metric 0) x z z) :
    ∀ t ∈ Icc 0 T, ∀ (x : M) (z : TangentSpace I x),
      ε * S.scalar t x * (S.base.metric t).inner x z z ≤ ricciTensor (S.base.metric t) x z z := by
  have hric (t : ℝ) (x : M) (z : TangentSpace I x) :
      twoTensorSecToFamily S.ricci t x z z = ricciTensor (S.base.metric t) x z z := by
    exact metricRicciAt_apply_eq_ricciTensor (S.base.metric t) x z z
  intro t ht x z
  have hlim : Tendsto (fun k : ℝ => k * S.scalar t x * (S.base.metric t).inner x z z)
      (𝓝[<] ε) (𝓝 (ε * S.scalar t x * (S.base.metric t).inner x z z)) :=
    (continuous_id.mul continuous_const |>.mul continuous_const).continuousWithinAt
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hlt : k < ε := hk
  apply sub_nonneg.mp
  rw [← hric]
  apply pinch_solution_closed hS hT (hlt.trans_le hε) hdim hslab hregular _ t ht x z
  intro y v
  change 0 ≤ twoTensorSecToFamily S.ricci 0 y v v - k * S.scalar 0 y * (S.base.metric 0).inner y v v
  rw [hric]
  apply sub_nonneg.mpr
  apply le_trans _ (hinit y v)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hlt.le (hscalar y))
    (metric_inner_self_nonneg _ _ _)

end DifferentialGeometry.PDE.RicciFlow
