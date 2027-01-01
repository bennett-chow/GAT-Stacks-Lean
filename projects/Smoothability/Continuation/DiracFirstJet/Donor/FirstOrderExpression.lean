import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Selected original chart coefficient definitions and identities. -/
noncomputable section
namespace IndexTheory.Index.FirstOrderGraphMollification
variable {E V W ι : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]
  [Fintype ι]
/-- The actual classical finite-direction first-order expression. -/
def firstOrder (a : ι → E → V →L[ℝ] W) (b : E → V →L[ℝ] W)
    (v : ι → E) (u : E → V) (x : E) : W :=
  (∑ j, a j x (fderiv ℝ u x (v j))) + b x (u x)

end IndexTheory.Index.FirstOrderGraphMollification
