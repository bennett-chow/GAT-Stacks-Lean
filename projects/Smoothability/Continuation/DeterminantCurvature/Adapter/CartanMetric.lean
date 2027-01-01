import Continuation.SpinCCompatibility.Donor.CartanFrame4
import Continuation.DeterminantCurvature.Adapter.CoframeMetric

/-! Selected narrow coframe adapter. See source-provenance.json for exact original ranges,
proof changes, and the fact that main owns all compilation. -/

namespace IndexTheory.Index
noncomputable section
open Bundle Filter Set
open scoped Manifold ContDiff Topology

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ V H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {B : M → Type*} [TopologicalSpace (TotalSpace E B)]
  [∀ x, NormedAddCommGroup (B x)] [∀ x, InnerProductSpace ℝ (B x)]
  [FiberBundle E B] [VectorBundle ℝ E B] [ContMDiffVectorBundle 1 E B I]

/-- Metric compatibility produces skew-adjoint column-frame coefficients. -/
theorem cartanFrameConnection_mem_skewAdjoint [IsContMDiffRiemannianBundle I 1 E B]
    {cov : CovariantDerivative I E B} (hcov : cov.IsMetricCompatible)
    (q : ∀ x, B x ≃ₗᵢ[ℝ] E) {x : M}
    (hq : ∀ u : E, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace E B)) x)
    (X : TangentSpace I x) :
    cartanFrameConnection cov q x X ∈ skewAdjoint.submodule ℝ (E →L[ℝ] E) := by
  exact (skewAdjoint.submodule ℝ (E →L[ℝ] E)).neg_mem
    (hcov.coframeConnectionForm_identity_mem_skewAdjoint q hq X)

/-- The entrywise skew relation in any orthonormal model basis follows from
metric compatibility. -/
theorem cartanFrameConnection_inner_skew [IsContMDiffRiemannianBundle I 1 E B]
    {cov : CovariantDerivative I E B} (hcov : cov.IsMetricCompatible)
    (q : ∀ x, B x ≃ₗᵢ[ℝ] E) {x : M}
    (hq : ∀ u : E, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace E B)) x)
    (X : TangentSpace I x) (u v : E) :
    inner ℝ u (cartanFrameConnection cov q x X v) =
      -inner ℝ v (cartanFrameConnection cov q x X u) := by
  have h := cartanFrameConnection_mem_skewAdjoint hcov q hq X
  change star (cartanFrameConnection cov q x X) = -cartanFrameConnection cov q x X at h
  calc
    inner ℝ u (cartanFrameConnection cov q x X v) =
        inner ℝ (cartanFrameConnection cov q x X v) u := real_inner_comm _ _
    _ = inner ℝ v (star (cartanFrameConnection cov q x X) u) := by
      rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right]
    _ = -inner ℝ v (cartanFrameConnection cov q x X u) := by
      rw [h, neg_apply, inner_neg_right]

end
end IndexTheory.Index
