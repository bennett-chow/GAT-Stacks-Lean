/-
Copyright (c) 2026 CheegerColdingNaber contributors. All rights reserved.
No redistribution license has been selected.
No license is granted by this file.
Authors: CheegerColdingNaber contributors
-/
import Mathlib.Topology.VectorBundle.Riemannian
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.Positivity

/-!
# Positive rescaling of Riemannian metrics on fibers

Rescaling multiplies the actual bilinear form by a positive real constant. It
preserves the given fiber topology, and its induced norm scales by the square
root. All norms below are obtained from the canonical `RiemannianBundle` mechanism.
-/

open Bundle Bornology Set
open scoped Topology

namespace Bundle.RiemannianMetric
variable {B : Type*} {E : B → Type*}
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]

/-- Constant positive rescaling of a Riemannian metric on a family of fibers. -/
noncomputable def rescale (g : RiemannianMetric E) (c : ℝ) (hc : 0 < c) : RiemannianMetric E where
  inner b := c • g.inner b
  symm b v w := by
    change c * g.inner b v w = c * g.inner b w v
    rw [g.symm]
  pos b v hv := mul_pos hc (g.pos b v hv)
  continuousAt b := (g.continuousAt b).const_mul c
  isVonNBounded b := by
    let : RiemannianBundle E := ⟨g⟩
    apply (NormedSpace.isVonNBounded_ball ℝ (E b) (1 / Real.sqrt c)).subset
    intro v hv
    change c * g.inner b v v < 1 at hv
    rw [Metric.mem_ball, dist_zero_right]
    apply (sq_lt_sq₀ (norm_nonneg v) (by positivity : 0 ≤ 1 / Real.sqrt c)).mp
    rw [div_pow, one_pow, Real.sq_sqrt hc.le]
    have hn : ‖v‖ ^ 2 = g.inner b v v := (real_inner_self_eq_norm_sq v).symm
    rw [hn]
    exact (lt_div_iff₀ hc).mpr (by simpa only [mul_comm] using hv)

/-- A positive rescaling of the metric multiplies the induced fiber norm by `√c`. -/
theorem norm_rescale (g : RiemannianMetric E) (c : ℝ) (hc : 0 < c) (b : B) (v : E b) :
    letI : RiemannianBundle E := ⟨g.rescale c hc⟩
    ‖v‖ = Real.sqrt c * (letI : RiemannianBundle E := ⟨g⟩; ‖v‖) := by
  change Real.sqrt (c * g.inner b v v) = Real.sqrt c * Real.sqrt (g.inner b v v)
  exact Real.sqrt_mul hc.le _

/-- The induced extended norm has the same scaling law. -/
theorem enorm_rescale (g : RiemannianMetric E) (c : ℝ) (hc : 0 < c) (b : B) (v : E b) :
    letI : RiemannianBundle E := ⟨g.rescale c hc⟩
    ‖v‖ₑ = ENNReal.ofReal (Real.sqrt c) * (letI : RiemannianBundle E := ⟨g⟩; ‖v‖ₑ) := by
  simpa only [← ofReal_norm, ENNReal.ofReal_mul (Real.sqrt_nonneg c)] using
    congrArg ENNReal.ofReal (g.norm_rescale c hc b v)

end Bundle.RiemannianMetric
