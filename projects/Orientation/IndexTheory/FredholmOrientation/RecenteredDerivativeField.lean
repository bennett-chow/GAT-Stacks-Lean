import IndexTheory.FredholmOrientation.ActualField
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linter

/-! Preserve the literal derivative when recentering a regular equation.
This identifies the product-derivative output with the joined-equation
input used by physical circle transport, without replacing a kernel by an
abstract space of the same dimension. -/

namespace IndexTheory.FredholmOrientation.RecenteredDerivativeField

variable {X Y Z : Type*}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Recentring the target leaves the exact derivative family unchanged.
The differentiability hypotheses are only required on the retained locus. -/
theorem iff_product
    (f : X → Y) (g : X → Z) (η : Z) (K : Set X)
    (hf : ∀ x ∈ K, DifferentiableAt ℝ f x)
    (hg : ∀ x ∈ K, DifferentiableAt ℝ g x) (ind : ℤ) :
    ActualField.Exists (fun x : K => fderiv ℝ (fun y => (f y, g y - η)) x.val) ind ↔
      ActualField.Exists (fun x : K => (fderiv ℝ f x.val).prod (fderiv ℝ g x.val)) ind := by
  have heq : (fun x : K => fderiv ℝ (fun y => (f y, g y - η)) x.val) =
      fun x : K => (fderiv ℝ f x.val).prod (fderiv ℝ g x.val) := by
    funext x
    exact ((hf x.val x.property).hasFDerivAt.prodMk
      ((hg x.val x.property).hasFDerivAt.sub_const η)).fderiv
  rw [heq]

end IndexTheory.FredholmOrientation.RecenteredDerivativeField

#lint- only unusedArguments simpNF checkType synTaut
