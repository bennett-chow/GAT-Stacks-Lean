import IndexTheory.Index.PhaseKernelFredholm
import IndexTheory.Index.UniversalPhaseSplit4
import IndexTheory.Index.LevelSetFredholmCriticalValues
import Mathlib.Tactic.Linter
noncomputable section
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
namespace IndexTheory.Index.PhaseInvariantObservable
open scoped ContDiff
variable {P E F Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℂ E] [NormedSpace ℝ E] [IsScalarTower ℝ ℂ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Differentiate actual shifted Circle invariance; the observable kills the
genuine physical orbit vector in the unchanged product norm. -/
theorem fderiv_shiftCircle_eq_zero (g : P × E → Z) (u : E)
    (hg : ContDiff ℝ ∞ g)
    (hi : ∀ (z : Circle) x, g (UniversalCircle4.shiftCircle u z x)=g x) (x : P × E) :
    fderiv ℝ g x (0,Complex.I • (u+x.2))=0 := by
  have ho : HasDerivAt (fun t : ℝ => UniversalCircle4.shiftCircle u (Circle.exp t) x)
      (0,Complex.I • (u+x.2)) 0 := by
    convert (RegularPhaseSlice.hasDerivAt_orbit (x.1,u+x.2)).sub_const (0,u) using 1
    · funext t
      apply Prod.ext
      · simp [UniversalCircle4.shiftCircle]
      · rfl
    · rfl
  have hz : UniversalCircle4.shiftCircle u (Circle.exp (0 : ℝ)) x=x := by
    ext <;> simp [UniversalCircle4.shiftCircle]
  have hd : HasFDerivAt g (fderiv ℝ g x)
      (UniversalCircle4.shiftCircle u (Circle.exp (0 : ℝ)) x) :=
    hz.symm ▸ (hg.differentiable (by simp) x).hasFDerivAt
  have hh := hd.comp_hasDerivAt 0 ho
  have he : (fun t : ℝ => g (UniversalCircle4.shiftCircle u (Circle.exp t) x))=
      fun _ => g x := funext (fun t => hi (Circle.exp t) x)
  change HasDerivAt (fun t : ℝ => g (UniversalCircle4.shiftCircle u (Circle.exp t) x)) _ _ at hh
  rw [he] at hh
  exact hh.unique (hasDerivAt_const 0 (g x))

variable [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- The literal tangent observable on a genuine transverse phase equation
loses one Fredholm index and preserves its full surjectivity condition. -/
theorem phase_restricted_observable (G : P × E → F) (J : P × E → F × ℝ)
    (g : P × E → Z) (u : E) (x : P × E) (L : P × E →L[ℝ] ℝ)
    (hg : ContDiff ℝ ∞ g)
    (hi : ∀ (z : Circle) y, g (UniversalCircle4.shiftCircle u z y)=g y)
    (hJ : HasFDerivAt J ((fderiv ℝ G x).prod L) x)
    (hG : fderiv ℝ G x (0,Complex.I • (u+x.2))=0)
    (hL : L (0,Complex.I • (u+x.2))≠0)
    (hfred : (LevelSetFredholmCriticalValues.restrictedDerivative G g x).IsFredholm) :
    (LevelSetFredholmCriticalValues.restrictedDerivative J g x).IsFredholm ∧
    (LevelSetFredholmCriticalValues.restrictedDerivative J g x).toLinearMap.index =
      (LevelSetFredholmCriticalValues.restrictedDerivative G g x).toLinearMap.index-1 ∧
    (Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative J g x) ↔
      Function.Surjective (LevelSetFredholmCriticalValues.restrictedDerivative G g x)) := by
  have h := PhaseKernelFredholm.joint_restriction_fredholm
    (fderiv ℝ G x) (fderiv ℝ g x) hfred L (0,Complex.I • (u+x.2))
    hG (fderiv_shiftCircle_eq_zero g u hg hi x) hL
  unfold LevelSetFredholmCriticalValues.restrictedDerivative
  rw [hJ.fderiv]
  exact h

end IndexTheory.Index.PhaseInvariantObservable
#lint- only unusedArguments simpNF synTaut
