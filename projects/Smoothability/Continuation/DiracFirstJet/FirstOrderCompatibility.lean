import Continuation.DiracFirstJet.Donor.FirstOrderExpression
import Smoothability.Analysis.FirstOrderGraphMollification

/-! Literal correspondence with the accepted original first-order expression. -/
noncomputable section
namespace Smoothability.DiracFirstJet
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

/-- Both projects use exactly the same finite-direction differential expression. -/
theorem firstOrder_eq_original (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) (u : E → V) :
    IndexTheory.Index.FirstOrderGraphMollification.firstOrder a b v u =
      Smoothability.FirstOrderGraphMollification.firstOrder a b v u := rfl
end Smoothability.DiracFirstJet
