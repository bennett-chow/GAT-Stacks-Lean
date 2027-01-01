import Continuation.SpinCCompatibility.Donor.CoframeConnection4

/-! Literal donor column-frame connection and its evaluation on frame sections. -/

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

/-- The column-frame connection is the negative of the upstream coframe form.
For the frame vectors `eⱼ = q⁻¹bⱼ`, its coefficients are `q(∇eⱼ)`. -/
def cartanFrameConnection (cov : CovariantDerivative I E B)
    (q : ∀ x, B x ≃ₗᵢ[ℝ] E) (x : M) :
    TangentSpace I x →L[ℝ] E →L[ℝ] E :=
  -cov.coframeConnectionForm q x

/-- An explicit sign check against the actual covariant derivative of a frame
section, rather than a convention imposed on an arbitrary connection matrix. -/
theorem cartanFrameConnection_apply (cov : CovariantDerivative I E B)
    (q : ∀ x, B x ≃ₗᵢ[ℝ] E) {x : M}
    (hq : ∀ u : E, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace E B)) x)
    (X : TangentSpace I x) (u : E) :
    cartanFrameConnection cov q x X u = q x (cov (fun y => (q y).symm u) x X) := by
  rw [cartanFrameConnection, neg_apply, neg_apply,
    cov.coframeConnectionForm_identity_apply q hq, neg_neg]

end
end IndexTheory.Index
