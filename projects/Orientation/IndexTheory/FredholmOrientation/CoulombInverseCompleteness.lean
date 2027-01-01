import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Topology.UniformSpace.Equiv
import Mathlib.Tactic.Linter

/-! The supplied two-sided bounded Coulomb inverse already implies
completeness of its curvature target. No extra Banach-space assumption is
needed in the final handoff. -/

namespace IndexTheory.FredholmOrientation.CoulombInverseCompleteness

variable {P Z : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]

theorem complete_target [CompleteSpace P] (L : P →L[ℝ] Z) (T : Z →L[ℝ] P)
    (hr : L.comp T = ContinuousLinearMap.id ℝ Z)
    (hl : T.comp L = ContinuousLinearMap.id ℝ P) : CompleteSpace Z := by
  let e := ContinuousLinearEquiv.equivOfInverse L T
    (fun p => congrArg (fun A : P →L[ℝ] P => A p) hl)
    (fun z => congrArg (fun A : Z →L[ℝ] Z => A z) hr)
  let q : P ≃ᵤ Z := {
    toEquiv := e.toEquiv
    uniformContinuous_toFun := L.uniformContinuous
    uniformContinuous_invFun := T.uniformContinuous }
  exact q.completeSpace_iff.mp inferInstance

end IndexTheory.FredholmOrientation.CoulombInverseCompleteness

#lint- only unusedArguments simpNF checkType synTaut
