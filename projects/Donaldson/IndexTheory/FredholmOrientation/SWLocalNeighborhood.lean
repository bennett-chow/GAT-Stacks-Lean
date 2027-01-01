import IndexTheory.FredholmOrientation.S06LocalNeighborhood
import IndexTheory.FredholmOrientation.SWDiracNeighborhood
import Mathlib.Tactic.Linter

/-! Generic R5 upstairs orientation from the actual smooth Fredholm Dirac
family and compact curvature correction. No global regularity of G, bounded
right-inverse family, curvature index or constant-index premise is supplied.
All regularity and splitting used by the construction are local to K and
its retained open regular neighborhood. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.SWLocalNeighborhood

open IndexTheory.Index S06FieldInterface
open scoped ContDiff

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Preferred R5 endpoint with all auxiliary index/splitting obligations
derived internally from the retained original operators. -/
theorem kernelOrientationNear
    (G : P × E → F) (f₁ f₂ : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G = fun x => D x.1 (u + x.2))
    (hf₁ : f₁ = fun x => B (u + x.2) (u + x.2) - (c + L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v) = B v v)
    (hD : ∀ a, (D a).IsFredholm)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (h₂ : ContDiff ℝ ∞ f₂)
    (hcompact : ∀ x, IsCompactOperator (fderiv ℝ f₁ x - fderiv ℝ f₂ x)) :
    ∀ T3 : Z →L[ℝ] P,
      L.comp T3 = ContinuousLinearMap.id ℝ Z →
      T3.comp L = ContinuousLinearMap.id ℝ P →
      ∀ η : Z, KernelOrientationNear G f₁ u η := by
  intro T3 hr hl η
  exact S06LocalNeighborhood.kernelOrientationNear G (fun x => D x.1) u f₁ f₂ L hg
    (SWShapeNeighborhood.dirac_slice G D u hG hg) (fun x => hD x.1) hsecond
    (D 0).toLinearMap.index (fun x => SWDiracNeighborhood.index_at_zero G D u hG hg hD x.1)
    T3 hr hl (SWShapeNeighborhood.curvature_smooth f₁ L B c u hf₁) h₂ hcompact
    (SWShapeNeighborhood.dirac_circle G D u hG)
    (SWShapeNeighborhood.curvature_circle f₁ L B c u hf₁ hinv) η

end IndexTheory.FredholmOrientation.SWLocalNeighborhood

#lint- only unusedArguments simpNF checkType synTaut
