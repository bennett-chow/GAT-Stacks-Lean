/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.AnalyticMMP.TerminalMetric.OrderedRecoveryLimits
import RicciFlow.Analysis.Metric.ScalarDistanceRecovery

/-!
# Selected-clock recovery for scalar distance

The chosen clocks need only tend to zero through positive values. Scalar
differentiability supplies convergence of the signed distance quotients;
the triangle inequality bounds them by the geometric step quotients.
Separate eventual mass, endpoint and action budgets then bound the derivative.
No limit or metric derivative of the nonnegative step quotient is assumed.
The actual geometric producers of the source budgets remain separate.
-/

noncomputable section
namespace AnalyticMMP.TerminalMetric
open MeasureTheory Filter
open scoped Topology
/-- Selected source budgets control a scalar distance derivative, without a metric derivative. -/
theorem deriv_distance_le_of_selected_recovery_budgets
    {Z : Type*} [PseudoMetricSpace Z] (γ : ℝ → Z) (p : Z) (s : ℝ)
    (hd : DifferentiableAt ℝ (fun r => dist p (γ r)) s)
    {J : Type*} {f : Filter J} [f.NeBot] {t M E A : J → ℝ} {m e a L : ℝ}
    (ht : Tendsto t f (nhds 0)) (htpos : ∀ᶠ i in f, 0 < t i)
    (hm : 0 < m) (hL : 0 < L) (he : 0 ≤ e) (ha : 0 ≤ a)
    (hM : ∀ η > 0, ∀ᶠ i in f, m - η ≤ M i)
    (hE : ∀ η > 0, ∀ᶠ i in f, E i ≤ e + η)
    (hA : ∀ η > 0, ∀ᶠ i in f, A i ≤ a + η)
    (hbound : ∀ᶠ i in f,
      dist (γ s) (γ (s + t i)) / t i ≤
        E i / (L * M i) + Real.sqrt (A i / (L * M i))) :
    deriv (fun r => dist p (γ r)) s ≤ e / (L * m) + Real.sqrt (a / (L * m)) := by
  apply le_normalizedRecoveryBound_of_eventual_budgets
    (Metric.tendsto_signed_distance_quotient γ p s hd ht htpos) hm hL he ha hM hE hA
  filter_upwards [htpos, hbound] with i hti hbi
  exact (Metric.signed_distance_quotient_le γ p s hti).trans hbi
end AnalyticMMP.TerminalMetric

