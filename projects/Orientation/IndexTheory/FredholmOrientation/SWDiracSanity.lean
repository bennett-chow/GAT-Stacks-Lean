import IndexTheory.FredholmOrientation.SWDiracNeighborhood
import IndexTheory.FredholmOrientation.S06Sanity
import Mathlib.Tactic.Linter

/-! The reduced analytic producer applies to the same nonempty finite model,
without a supplied curvature-index theorem or constant-index theorem. -/

noncomputable section
set_option Elab.async false

namespace IndexTheory.FredholmOrientation.SWDiracSanity

open IndexTheory.Index FiniteCurvatureData S06FieldInterface

theorem neighborhoods (η : ℝ) : KernelOrientationNear equation curvature 0 η := by
  refine SWDiracNeighborhood.kernelOrientationNear equation curvature curvature (fun _ => dirac)
    (ContinuousLinearMap.id ℝ ℝ) 0 0 0 ?_ ?_ equation.contDiff ?_ ?_
    (fun _ => dirac_fredholm) curvature_derivative curvature.contDiff ?_
    (ContinuousLinearMap.id ℝ ℝ) (by simp) (by simp) η
  · funext x
    simp [equation, dirac]
  · funext x
    simp [curvature]
  · intro z v
    simp
  · intro x _ _
    refine ⟨equationInverse, ?_⟩
    rw [equation.fderiv]
    exact equation_split
  · intro x
    simpa using (isCompactOperator_zero : IsCompactOperator (0 : Ambient →L[ℝ] ℝ))

end IndexTheory.FredholmOrientation.SWDiracSanity

#lint- only unusedArguments simpNF checkType synTaut
