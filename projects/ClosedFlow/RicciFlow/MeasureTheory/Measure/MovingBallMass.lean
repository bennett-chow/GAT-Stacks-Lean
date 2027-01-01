/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.MeasureTheory.Measure.WeakBallMass
/-! # Weak convergence and large moving balls -/
universe u v w
open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal Topology
namespace MeasureTheory.ProbabilityMeasure
/-- Convergent moving centers have a uniformly large ball under weak probability convergence;
the limiting center need not lie in the support. -/
theorem exists_pos_eventually_lt_moving_ball
    {Z ι : Type*} [MetricSpace Z] [MeasurableSpace Z] [BorelSpace Z]
    {l : Filter ι} {μn : ι → ProbabilityMeasure Z} {μ : ProbabilityMeasure Z}
    (hμ : Tendsto μn l (𝓝 μ)) {xn : ι → Z} {x : Z} (hx : Tendsto xn l (𝓝 x))
    {a : ℝ≥0∞} (ha : a < 1) :
    ∃ R > 0, ∀ᶠ n in l, a < (μn n : Measure Z) (Metric.ball (xn n) R) := by
  obtain ⟨R, hR, hmass⟩ := exists_pos_eventually_lt_measure_ball hμ x ha
  refine ⟨R + 1, by linarith, ?_⟩
  filter_upwards [hmass, hx.eventually (Metric.ball_mem_nhds x zero_lt_one)] with n hn hnx
  apply hn.trans_le
  apply measure_mono
  intro y hy
  rw [Metric.mem_ball] at hy ⊢
  have hd := dist_triangle y x (xn n)
  rw [dist_comm x (xn n)] at hd
  linarith
end MeasureTheory.ProbabilityMeasure
