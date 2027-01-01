import IndexTheory.FredholmOrientation.SWLocalNeighborhood
import Mathlib.Tactic.Linter

/-! The preferred R5 producer with Pro's explicitly supplied real structures
and scalar towers. Transport of those structures retains the original maps,
derivatives, equation fiber and kernel-orientation predicate. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.CompatibleSWNeighborhood

open S06FieldInterface
open scoped ContDiff

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [rE : NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [rF : NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- R5 with the real scalar structures already carried by the consumer. -/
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
  have hE : NormedSpace.restrictScalars ℝ ℂ E = rE := NormedSpace.restrictScalars_eq ℝ ℂ
  have hF : NormedSpace.restrictScalars ℝ ℂ F = rF := NormedSpace.restrictScalars_eq ℝ ℂ
  cases hE
  cases hF
  exact SWLocalNeighborhood.kernelOrientationNear G f₁ f₂ D L B c u
    hG hf₁ hg hinv hD hsecond h₂ hcompact

end IndexTheory.FredholmOrientation.CompatibleSWNeighborhood

#lint- only unusedArguments simpNF checkType synTaut
