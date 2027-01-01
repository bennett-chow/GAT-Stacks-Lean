import Continuation.DiracFirstJet.FirstOrderCompatibility
import Smoothability.Analysis.SupportedGraphMollification

/-! Support preservation for the unchanged original finite-direction operator. -/
noncomputable section
namespace IndexTheory.Index.SupportedMollification
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [Fintype ι]

/-- The original expression cannot enlarge the topological support of its input. -/
theorem tsupport_firstOrder_subset
    (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W) (v : ι → E) (u : E → V) :
    tsupport (FirstOrderGraphMollification.firstOrder a b v u) ⊆ tsupport u := by
  rw [Smoothability.DiracFirstJet.firstOrder_eq_original]
  exact Smoothability.SupportedMollification.tsupport_firstOrder_subset a b v u
end IndexTheory.Index.SupportedMollification
