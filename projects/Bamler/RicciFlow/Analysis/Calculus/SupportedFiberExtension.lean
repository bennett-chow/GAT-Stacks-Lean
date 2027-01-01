/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Extension of an actually supported fiber restriction

A function is only assumed regular on its genuine open fiber ball. If it is
zero outside a smaller closed ball within that domain, its indicated restriction
extends with the same joint regularity. No support or regularity is assumed for
the raw function outside the original fiber domain.
-/

set_option autoImplicit false
noncomputable section
open Set Filter
open scoped ContDiff Topology
namespace DifferentialGeometry.Analysis
variable {P E V F : Type*}
  [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℝ V] [NormedSpace ℝ F] in
/-- A strict zero collar extends a jointly continuous fiber function by zero.
The base can be any topological space; no differentiability is required. -/
theorem continuousOn_closedBall_fiber_indicator
    {X : Type*} [TopologicalSpace X] {A : Set X} (hA : IsOpen A)
    {r R : ℝ} (hRr : R < r) (f : X × V → F)
    (hf : ContinuousOn f (A ×ˢ Metric.ball 0 r))
    (hz : ∀ p ∈ A, ∀ v ∈ Metric.ball (0 : V) r, R < ‖v‖ → f (p, v) = 0) :
    ContinuousOn (fun z : X × V =>
      (Metric.closedBall (0 : V) R).indicator (fun v => f (z.1, v)) z.2)
      (A ×ˢ univ) := by
  intro z hzA
  by_cases hv : z.2 ∈ Metric.ball (0 : V) r
  · have hn := (hA.prod Metric.isOpen_ball).mem_nhds ⟨hzA.1, hv⟩
    apply ((hf.continuousAt hn).congr_of_eventuallyEq ?_).continuousWithinAt
    filter_upwards [hn] with w hw
    by_cases hwR : w.2 ∈ Metric.closedBall (0 : V) R
    · exact indicator_of_mem hwR _
    · rw [indicator_of_notMem hwR]
      exact (hz w.1 hw.1 w.2 hw.2
        (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hwR)).symm
  · have hvR : z.2 ∉ Metric.closedBall (0 : V) R :=
      fun h => hv (Metric.closedBall_subset_ball hRr h)
    have hn := (Metric.isClosed_closedBall.isOpen_compl.preimage continuous_snd).mem_nhds hvR
    apply (continuousAt_const (y := (0 : F))).congr_of_eventuallyEq _ |>.continuousWithinAt
    filter_upwards [hn] with w hw
    exact indicator_of_notMem hw _

omit [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedSpace ℝ V] [NormedSpace ℝ F] in
/-- The indicated fiber restriction agrees with the actual function on its
original domain, using only its actual zero values in the intervening annulus. -/
theorem closedBall_fiber_indicator_eqOn {A : Set P} {U : Set E} {r R : ℝ}
    (f : P × (E × V) → F)
    (hzero : ∀ p ∈ A, ∀ x ∈ U, ∀ v ∈ Metric.ball (0 : V) r,
      R < ‖v‖ → f (p, x, v) = 0) :
    EqOn (fun z : P × (E × V) =>
      (Metric.closedBall (0 : V) R).indicator (fun v => f (z.1, z.2.1, v)) z.2.2)
      f (A ×ˢ (U ×ˢ Metric.ball 0 r)) := by
  intro z hz
  change (Metric.closedBall (0 : V) R).indicator (fun v => f (z.1, z.2.1, v)) z.2.2 = f z
  by_cases hv : z.2.2 ∈ Metric.closedBall (0 : V) R
  · exact indicator_of_mem hv _
  · rw [indicator_of_notMem hv]
    exact (hzero z.1 hz.1 z.2.1 hz.2.1 z.2.2 hz.2.2
      (by simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hv)).symm

/-- A strict fiber collar makes the zero extension jointly Cm on the full
fiber space. Derivatives are those of the actual extended function; the raw
function outside its original normal ball is never used. -/
theorem contDiffOn_closedBall_fiber_indicator {A : Set P} {U : Set E}
    (hA : IsOpen A) (hU : IsOpen U) {r R : ℝ} (hRr : R < r)
    {m : ℕ∞ω} (f : P × (E × V) → F)
    (hf : ContDiffOn ℝ m f (A ×ˢ (U ×ˢ Metric.ball 0 r)))
    (hzero : ∀ p ∈ A, ∀ x ∈ U, ∀ v ∈ Metric.ball (0 : V) r,
      R < ‖v‖ → f (p, x, v) = 0) :
    ContDiffOn ℝ m (fun z : P × (E × V) =>
      (Metric.closedBall (0 : V) R).indicator (fun v => f (z.1, z.2.1, v)) z.2.2)
      (A ×ˢ (U ×ˢ univ)) := by
  intro z hz
  have heq := closedBall_fiber_indicator_eqOn f hzero
  by_cases hv : z.2.2 ∈ Metric.ball (0 : V) r
  · have hn := (hA.prod (hU.prod Metric.isOpen_ball)).mem_nhds ⟨hz.1, hz.2.1, hv⟩
    exact ((hf.contDiffAt hn).congr_of_eventuallyEq
      (heq.eventuallyEq_of_mem hn)).contDiffWithinAt
  · have hzR : z.2.2 ∉ Metric.closedBall (0 : V) R := by
      intro hzR
      exact hv (Metric.closedBall_subset_ball hRr hzR)
    have hn : {w : P × (E × V) | w.2.2 ∉ Metric.closedBall (0 : V) R} ∈ 𝓝 z :=
      (Metric.isClosed_closedBall.isOpen_compl.preimage continuous_snd.snd).mem_nhds hzR
    apply (contDiffAt_const (c := (0 : F))).congr_of_eventuallyEq _ |>.contDiffWithinAt
    filter_upwards [hn] with w hw
    exact indicator_of_notMem hw _

end DifferentialGeometry.Analysis
