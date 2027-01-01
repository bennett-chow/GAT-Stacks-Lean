import Continuation.DiracSupportedGraph.FiniteJetConvergence

/-! Finite first and ordered second jet sums without unfolding section norms. -/
namespace Smoothability.DiracH2SupportedGraph

/-- Combine two finite families into one jet index while preserving the scalar bound. -/
theorem bound_with_twoJet_sum {J W : Type*} [Fintype J] [NormedAddCommGroup W]
    (H C V : ℝ) (v : J → W) (w : J → J → W)
    (h : H ≤ C * (V + ∑ j, ‖v j‖ + ∑ i, ∑ j, ‖w i j‖)) :
    H ≤ C * (V + ∑ k : J ⊕ (J × J), ‖Sum.elim v (fun ij => w ij.1 ij.2) k‖) := by
  simpa only [Fintype.sum_sum_type, Fintype.sum_prod_type,
    Sum.elim_inl, Sum.elim_inr, ← add_assoc] using h

end Smoothability.DiracH2SupportedGraph
