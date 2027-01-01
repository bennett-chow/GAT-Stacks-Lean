import IndexTheory.FredholmOrientation.SWShapeNeighborhood
import IndexTheory.FredholmOrientation.CurvatureIndexFromDirac
import IndexTheory.Index.FredholmFamily
import Mathlib.Tactic.Linter

/-! The R5 handoff directly from genuine Dirac Fredholm data. The auxiliary
curvature Fredholm/index package and constancy of the complex index are now
proved internally using existing owner lemmas. No characteristic number or
orientation is assumed. The reference index is the actual index of D 0. -/

noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

namespace IndexTheory.FredholmOrientation.SWDiracNeighborhood

open Set Topology IndexTheory.Index S06FieldInterface
open scoped ContDiff

variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E]
  [NormedAddCommGroup F] [NormedSpace ℂ F]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Smoothness of the original G determines operator-norm continuity of D. -/
theorem continuous_dirac
    (G : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (hG : G = fun x => D x.1 (u + x.2)) (hg : ContDiff ℝ ∞ G) : Continuous D := by
  apply (ContinuousLinearMap.restrictScalarsIsometry ℂ E F ℝ ℝ).isEmbedding.continuous_iff.mpr
  have he : (fun a => (D a).restrictScalars ℝ) =
      fun a => (fderiv ℝ G (a, 0)).comp (ContinuousLinearMap.inr ℝ P E) := by
    funext a
    exact (SWShapeNeighborhood.dirac_slice G D u hG hg (a, 0)).symm
  change Continuous (fun a => (D a).restrictScalars ℝ)
  rw [he]
  exact ((hg.continuous_fderiv (by simp)).comp
    (continuous_id.prodMk continuous_const)).clm_comp continuous_const

/-- The complex index is the same genuine Fredholm index at the zero parameter. -/
theorem index_at_zero [CompleteSpace E]
    (G : P × E → F) (D : P → E →L[ℂ] F) (u : E)
    (hG : G = fun x => D x.1 (u + x.2)) (hg : ContDiff ℝ ∞ G)
    (hD : ∀ a, (D a).IsFredholm) (a : P) :
    (D a).toLinearMap.index = (D 0).toLinearMap.index :=
  index_eq_of_preconnected_fredholm_family D (continuous_dirac G D u hG hg) hD a 0

/-- Preferred analytic R5 producer: no separate curvature-index or constant-index
premise. Surjectivity of d(G,f₁) remains local to each compact set in the output. -/
theorem kernelOrientationNear [CompleteSpace P] [CompleteSpace E]
    (G : P × E → F) (f₁ f₂ : P × E → Z) (D : P → E →L[ℂ] F)
    (L : P →L[ℝ] Z) (B : E →L[ℝ] E →L[ℝ] Z) (c : Z) (u : E)
    (hG : G = fun x => D x.1 (u + x.2))
    (hf₁ : f₁ = fun x => B (u + x.2) (u + x.2) - (c + L x.1))
    (hg : ContDiff ℝ ∞ G)
    (hinv : ∀ (z : Circle) v, B ((z : ℂ) • v) ((z : ℂ) • v) = B v v)
    (hsplit : ∀ x : P × E, u + x.2 ≠ 0 → G x = 0 →
      ∃ S : F →L[ℝ] P × E, (fderiv ℝ G x).comp S = ContinuousLinearMap.id ℝ F)
    (hD : ∀ a, (D a).IsFredholm)
    (hsecond : ∀ x, HasFDerivAt f₂ (-L.comp (ContinuousLinearMap.fst ℝ P E)) x)
    (h₂ : ContDiff ℝ ∞ f₂)
    (hcompact : ∀ x, IsCompactOperator (fderiv ℝ f₁ x - fderiv ℝ f₂ x)) :
    ∀ T3 : Z →L[ℝ] P,
      L.comp T3 = ContinuousLinearMap.id ℝ Z →
      T3.comp L = ContinuousLinearMap.id ℝ P →
      ∀ η : Z, KernelOrientationNear G f₁ u η := by
  apply SWShapeNeighborhood.kernelOrientationNear G f₁ f₂ D L B c u hG hf₁ hg hinv
    hsplit hD hsecond h₂ (D 0).toLinearMap.index
    (index_at_zero G D u hG hg hD) hcompact
  intro T3 hr hl x hn hz
  obtain ⟨R, hR⟩ := hsplit x hn hz
  have hs : Function.Surjective (fderiv ℝ G x) := fun y =>
    ⟨R y, congrArg (fun A : F →L[ℝ] F => A y) hR⟩
  have hi := CurvatureIndexFromDirac.curvature_pair G f₁ f₂ L T3 hr hl x
    (D x.1) (hD x.1) (SWShapeNeighborhood.dirac_slice G D u hG hg x) hs
    (hsecond x) (hcompact x)
  exact ⟨hi.2.1, hi.2.2.2⟩

end IndexTheory.FredholmOrientation.SWDiracNeighborhood

#lint- only unusedArguments simpNF checkType synTaut
