import IndexTheory.FredholmOrientation.CompatibleSWNeighborhood
import IndexTheory.Index.QuadraticBilinearCalculus
import Mathlib.Tactic.Linter

/-! A corrected generic R5 producer in Pro's exact SW algebraic setting.
The additional analytic inputs are Fredholmness of the original complex
Dirac family and compactness of each partial quadratic operator. The latter
is the literal SW producer's Sobolev compactness result. The curvature-only
map is constructed internally; no restricted-index or stabilization facts
are requested from the caller. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.CompactQuadraticNeighborhood

open IndexTheory.Index S06FieldInterface
open scoped ContDiff

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E]
  [IsScalarTower ℝ ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℂ F] [NormedSpace ℝ F]
  [IsScalarTower ℝ ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- The corrected SW-shaped statement: the original complex Dirac operators
are Fredholm and the original partial quadratic operators are compact. -/
theorem kernelOrientationNear
    (G : P × E → F) (f₁ : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G = fun x => D x.1 (u + x.2))
    (hf₁ : f₁ = fun x => B (u + x.2) (u + x.2) - (c + L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hB : ∀ v w, B v w = B w v)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v) = B v v)
    (hD : ∀ a, (D a).IsFredholm)
    (hcompactB : ∀ v, IsCompactOperator (B v)) :
    ∀ T3 : Z →L[ℝ] P,
      L.comp T3 = ContinuousLinearMap.id ℝ Z →
      T3.comp L = ContinuousLinearMap.id ℝ P →
      ∀ η : Z, KernelOrientationNear G f₁ u η := by
  let f₂ : P × E → Z := fun x => -(c + L x.1)
  have hsecond (x : P × E) :
      HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x :=
    ((L.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ P E).hasFDerivAt).const_add c).neg
  have h₂ : ContDiff ℝ ∞ f₂ := by
    unfold f₂
    fun_prop
  have hc (x : P × E) : IsCompactOperator (fderiv ℝ f₁ x - fderiv ℝ f₂ x) := by
    have hL := (L.hasFDerivAt.comp x (ContinuousLinearMap.fst ℝ P E).hasFDerivAt).const_add c
    have hq := (QuadraticBilinearCalculus.hasFDerivAt_diagonal B hB (u + x.2)).comp x
      ((ContinuousLinearMap.snd ℝ P E).hasFDerivAt.const_add u)
    have hfirst : HasFDerivAt f₁
        (((2 : ℝ) • B (u + x.2)).comp (ContinuousLinearMap.snd ℝ P E) -
          L.comp (ContinuousLinearMap.fst ℝ P E)) x := by
      rw [hf₁]
      exact hq.sub hL
    rw [hfirst.fderiv, (hsecond x).fderiv]
    have he : (((2 : ℝ) • B (u + x.2)).comp (ContinuousLinearMap.snd ℝ P E) -
        L.comp (ContinuousLinearMap.fst ℝ P E)) -
        (-L.comp (ContinuousLinearMap.fst ℝ P E)) =
        ((2 : ℝ) • B (u + x.2)).comp (ContinuousLinearMap.snd ℝ P E) := by abel
    rw [he]
    exact ((hcompactB (u + x.2)).smul 2).comp_clm (ContinuousLinearMap.snd ℝ P E)
  exact CompatibleSWNeighborhood.kernelOrientationNear G f₁ f₂ D L B c u
    hG hf₁ hg hinv hD hsecond h₂ hc

end IndexTheory.FredholmOrientation.CompactQuadraticNeighborhood

#lint- only unusedArguments simpNF checkType synTaut
