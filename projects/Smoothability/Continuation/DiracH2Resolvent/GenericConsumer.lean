import Continuation.DiracH2Resolvent.ClosedGraphLift
import Mathlib.Analysis.Complex.Basic

/-! Concrete faithful-inclusion lift of the nonzero identity on the complex line. -/
example : ∃! Q : ℂ →L[ℂ] ℂ,
    (ContinuousLinearMap.id ℂ ℂ).comp Q = ContinuousLinearMap.id ℂ ℂ :=
  Smoothability.DiracH2Resolvent.existsUnique_continuous_lift_of_range
    (ContinuousLinearMap.id ℂ ℂ) Function.injective_id (ContinuousLinearMap.id ℂ ℂ)
    (fun x => ⟨x, rfl⟩)
