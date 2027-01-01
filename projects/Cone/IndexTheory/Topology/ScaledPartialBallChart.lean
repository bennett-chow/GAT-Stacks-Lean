import Mathlib.Geometry.Manifold.Instances.Real
import DifferentialGeometry.Topology.Manifold.BallChart.Defs
import Mathlib.Analysis.Normed.MulAction
import IndexTheory.Topology.LinearModelOrientation

/-! # Buffered ball charts by positive dilation of a chosen partial chart -/
noncomputable section
open Set Metric Manifold
open scoped Manifold ContDiff Topology
namespace DifferentialGeometry.Topology.BallChart
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] {n : ℕ}
local notation "En" => EuclideanSpace ℝ (Fin n)

/-- Dilate the chosen chart so its radius-`2r` buffer becomes the standard
radius-two buffer, retaining the literal point map `x ↦ c (r • x)`. -/
def ofScaledPartialDiffeomorph
    (c : PartialDiffeomorph (𝓡 n) I En M ∞)
    {r : ℝ} (hr : 0 < r) (hB : closedBall (0 : En) (2*r) ⊆ c.source) :
    BallChart n I M where
  chart := ((LinearEquiv.smulOfNeZero ℝ En r hr.ne').toContinuousLinearEquiv.toDiffeomorph).toPartialDiffeomorph.trans c
  closedBall_subset_source := by
    intro x hx
    refine ⟨mem_univ x,hB ?_⟩
    change r • x ∈ closedBall (0 : En) (2*r)
    rw [mem_closedBall_zero_iff]
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos hr]
    have hx' : ‖x‖ ≤ 2 := mem_closedBall_zero_iff.mp hx
    nlinarith

@[simp]
theorem ofScaledPartialDiffeomorph_apply
    (c : PartialDiffeomorph (𝓡 n) I En M ∞)
    {r : ℝ} (hr : 0 < r) (hB : closedBall (0 : En) (2*r) ⊆ c.source) (x : En) :
    (ofScaledPartialDiffeomorph c hr hB).chart x = c (r • x) := rfl

/-- The rescaled closed balls are the literal closed balls in the original
chosen chart, so previously proved radius-dependent identities still apply. -/
theorem ofScaledPartialDiffeomorph_image_closedBall
    (c : PartialDiffeomorph (𝓡 n) I En M ∞)
    {r : ℝ} (hr : 0 < r) (hB : closedBall (0 : En) (2*r) ⊆ c.source) (R : ℝ) :
    (ofScaledPartialDiffeomorph c hr hB).chart '' closedBall (0 : En) R =
      c '' closedBall (0 : En) (r*R) := by
  change (c ∘ fun x : En => r • x) '' closedBall (0 : En) R = _
  rw [image_comp]
  congr 1
  simpa only [Real.norm_eq_abs,abs_of_pos hr,smul_zero] using
    Metric.smul_image_closedBall hr.ne' (0 : En) R

theorem ofScaledPartialDiffeomorph_image_ball
    (c : PartialDiffeomorph (𝓡 n) I En M ∞)
    {r : ℝ} (hr : 0 < r) (hB : closedBall (0 : En) (2*r) ⊆ c.source) (R : ℝ) :
    (ofScaledPartialDiffeomorph c hr hB).chart '' ball (0 : En) R =
      c '' ball (0 : En) (r*R) := by
  change (c ∘ fun x : En => r • x) '' ball (0 : En) R = _
  rw [image_comp]
  congr 1
  simpa only [Real.norm_eq_abs,abs_of_pos hr,smul_zero] using
    Metric.smul_image_ball hr.ne' (0 : En) R

end DifferentialGeometry.Topology.BallChart
