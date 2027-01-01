import Continuation.SpinCCompatibility.Donor.CartanFrame4
import Continuation.DeterminantCurvature.Adapter.CoframeDerivative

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

/-- Coordinates in this convention give the familiar `d + ω` formula. -/
theorem cartanFrame_covariantDerivative (cov : CovariantDerivative I E B)
    (q : ∀ x, B x ≃ₗᵢ[ℝ] E) {x : M}
    (hq : ∀ u : E, ContMDiffAt I (I.prod 𝓘(ℝ, E)) 1
      (fun y => (⟨y, (q y).symm u⟩ : TotalSpace E B)) x)
    {s : ∀ y, B y}
    (hs : MDifferentiableAt I (I.prod 𝓘(ℝ, E))
      (fun y => (⟨y, s y⟩ : TotalSpace E B)) x) (X : TangentSpace I x) :
    q x (cov s x X) = mvfderiv I (fun y => q y (s y)) x X +
      cartanFrameConnection cov q x X (q x (s x)) := by
  simpa only [cartanFrameConnection, neg_apply, sub_eq_add_neg] using
    cov.coframe_covariantDerivative q hq hs X

end
end IndexTheory.Index
