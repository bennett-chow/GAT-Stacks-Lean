import Mathlib.Analysis.Normed.Operator.Prod

/-! Extend a genuine lower bound from a dense input family by continuity. -/
noncomputable section
open Set Topology
namespace Smoothability.DiracH2Graph
variable {S X Y Z : Type*}
  [NormedAddCommGroup X] [NormedAddCommGroup Y] [NormedAddCommGroup Z]

/-- A lower estimate on a dense family extends to the completed continuous pair. -/
theorem exists_completed_lower_bound
    (e : S → X) (he : DenseRange e) (j : X → Y) (D : X → Z)
    (hj : Continuous j) (hD : Continuous D) (a : S → Y) (b : S → Z)
    (hje : ∀ s, j (e s) = a s) (hDe : ∀ s, D (e s) = b s)
    (hbound : ∃ C : ℝ, 0 ≤ C ∧ ∀ s, ‖e s‖ ≤ C * (‖a s‖ + ‖b s‖)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x, ‖x‖ ≤ C * (‖j x‖ + ‖D x‖) := by
  obtain ⟨C, hC, hbound⟩ := hbound
  refine ⟨C, hC, ?_⟩
  apply isClosed_property he
    (isClosed_le continuous_norm (continuous_const.mul (hj.norm.add hD.norm)))
  intro s
  change ‖e s‖ ≤ C * (‖j (e s)‖ + ‖D (e s)‖)
  rw [hje, hDe]
  exact hbound s

end Smoothability.DiracH2Graph
