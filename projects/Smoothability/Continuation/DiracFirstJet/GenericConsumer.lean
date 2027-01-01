import Continuation.DiracFirstJet.Donor.SmoothCommutator

/-! A concrete nonzero coefficient commutator for the actual first-order expression. -/
noncomputable section
open IndexTheory.Index.FirstOrderGraphMollification
namespace Smoothability.DiracFirstJetConsumer

private def scalarOperator (u : ℝ → ℝ) : ℝ → ℝ :=
  firstOrder (ι := Unit) (fun _ x => x • ContinuousLinearMap.id ℝ ℝ)
    (fun _ => 0) (fun _ => 1) u

private theorem scalarOperator_id : scalarOperator id = id := by
  funext x
  simp [scalarOperator, firstOrder]

private theorem scalarOperator_one : scalarOperator (fun _ => 1) = 0 := by
  funext x
  simp [scalarOperator, firstOrder]

/-- For P = x times d/dx, the actual commutator on u(x)=x at x=1 is -1. -/
theorem scalar_commutator_value :
    scalarOperator (fun y => fderiv ℝ (id : ℝ → ℝ) y 1) 1 -
      fderiv ℝ (scalarOperator id) 1 1 = -1 := by
  simp only [fderiv_id, ContinuousLinearMap.id_apply, scalarOperator_one,
    scalarOperator_id, Pi.zero_apply, zero_sub]

/-- The coefficient derivative term is not silently discarded. -/
theorem scalar_commutator_ne_zero :
    scalarOperator (fun y => fderiv ℝ (id : ℝ → ℝ) y 1) 1 -
      fderiv ℝ (scalarOperator id) 1 1 ≠ 0 := by
  rw [scalar_commutator_value]
  norm_num
end Smoothability.DiracFirstJetConsumer
