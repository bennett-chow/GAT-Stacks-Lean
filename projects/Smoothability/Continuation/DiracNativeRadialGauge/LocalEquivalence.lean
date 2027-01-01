import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A smooth local frame is a germ of genuine continuous linear equivalences. -/
noncomputable section
open Filter
open scoped Topology ContDiff
namespace ContinuousLinearMap.IsInvertible
variable {V E F : Type*}
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Near a point where a smooth family is invertible, it is represented by genuine
continuous linear equivalences with exactly the same coefficient germ and regularity. -/
theorem exists_contDiffAt_equiv {A : V → E →L[ℝ] F} {x : V} {n : ℕ∞ω}
    (h : (A x).IsInvertible) (hA : ContDiffAt ℝ n A x) :
    ∃ P : V → E ≃L[ℝ] F,
      (fun y => (P y).toContinuousLinearMap) =ᶠ[𝓝 x] A ∧
        ContDiffAt ℝ n (fun y => (P y).toContinuousLinearMap) x := by
  classical
  let P (y : V) : E ≃L[ℝ] F :=
    if hy : (A y).IsInvertible then hy.choose else h.choose
  have heq : (fun y => (P y).toContinuousLinearMap) =ᶠ[𝓝 x] A := by
    filter_upwards [hA.continuousAt.eventually h.eventually_nhds] with y hy
    simp only [P, dite_eq_left hy]
    exact hy.choose_spec
  exact ⟨P, heq, hA.congr_of_eventuallyEq heq⟩

end ContinuousLinearMap.IsInvertible
