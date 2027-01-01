import Continuation.SpinCCompatibility.Donor.CoframeConnection4
import Mathlib.Geometry.Manifold.VectorBundle.CovariantDerivative.Metric
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! Selected narrow coframe adapter. See source-provenance.json for exact original ranges,
proof changes, and the fact that main owns all compilation. -/

noncomputable section

open Bundle Filter Set
open scoped Manifold ContDiff Topology

namespace CovariantDerivative

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]
  {V : M → Type*} [TopologicalSpace (TotalSpace F V)]
  [∀ x, NormedAddCommGroup (V x)] [∀ x, InnerProductSpace ℝ (V x)]
  [FiberBundle F V] [VectorBundle ℝ F V] [ContMDiffVectorBundle 1 F V I]

theorem IsMetricCompatible.coframeConnectionForm_identity_mem_skewAdjoint
    [IsContMDiffRiemannianBundle I 1 F V]
    {cov : CovariantDerivative I F V} (hcov : cov.IsMetricCompatible)
    (q : ∀ y, V y ≃ₗᵢ[ℝ] F) {x : M}
    (hq : ∀ w : F, ContMDiffAt I (I.prod 𝓘(ℝ, F)) 1
      (fun y => (⟨y, (q y).symm w⟩ : TotalSpace F V)) x)
    (X : TangentSpace I x) :
    cov.coframeConnectionForm q x X ∈ skewAdjoint.submodule ℝ (F →L[ℝ] F) := by
  change star (cov.coframeConnectionForm q x X) = -cov.coframeConnectionForm q x X
  apply ContinuousLinearMap.ext
  intro w
  apply ext_inner_left ℝ
  intro v
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    neg_apply, inner_neg_right]
  have h := hcov.mvfderiv_inner_eq (fun _ => X)
    ((hq v).mdifferentiableAt (by simp)) ((hq w).mdifferentiableAt (by simp))
  simp only [LinearIsometryEquiv.inner_map_map, mvfderiv_const, zero_apply] at h
  rw [cov.coframeConnectionForm_identity_apply q hq X v,
    cov.coframeConnectionForm_identity_apply q hq X w,
    inner_neg_left, inner_neg_right, neg_neg]
  rw [← (q x).symm.inner_map_map, ← (q x).symm.inner_map_map]
  simp only [LinearIsometryEquiv.symm_apply_apply]
  linarith

end CovariantDerivative
end
