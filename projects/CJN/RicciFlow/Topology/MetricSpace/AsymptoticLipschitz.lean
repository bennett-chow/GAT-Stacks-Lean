/-
Copyright (c) 2026 RicciFlow contributors. All rights reserved.
No license is granted by this file.
Authors: RicciFlow contributors
-/
import Mathlib.Topology.MetricSpace.Lipschitz
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Topology.Semicontinuity.Basic

/-! The asymptotic Lipschitz constant is the infimum of all Lipschitz bounds
on positive-radius neighborhoods. It agrees with the local constant used in
Ambrosio--Honda, arXiv:1605.07908v3, equation (2.2); it is not defined by the
single-point difference quotient. No regularity of the input is assumed. -/

noncomputable section
open Set Filter
open scoped Topology ENNReal NNReal
namespace Metric
variable {X : Type*} [PseudoMetricSpace X]

/-- The local asymptotic Lipschitz constant, with value infinity when no finite
Lipschitz bound exists on any neighborhood. -/
def asymptoticLipschitz (f : X → ℝ) (x : X) : ℝ≥0∞ :=
  ⨅ (r : ℝ) (_ : 0 < r) (K : ℝ≥0) (_ : LipschitzOnWith K f (ball x r)), (K : ℝ≥0∞)

theorem asymptoticLipschitz_le_of_lipschitzOn {f : X → ℝ} {x : X} {r : ℝ}
    (hr : 0 < r) {K : ℝ≥0} (h : LipschitzOnWith K f (ball x r)) :
    asymptoticLipschitz f x ≤ K := by
  exact iInf_le_of_le r (iInf_le_of_le hr (iInf_le_of_le K (iInf_le _ h)))

theorem asymptoticLipschitz_lt_iff {f : X → ℝ} {x : X} {c : ℝ≥0∞} :
    asymptoticLipschitz f x < c ↔
      ∃ r > 0, ∃ K : ℝ≥0, LipschitzOnWith K f (ball x r) ∧ (K : ℝ≥0∞) < c := by
  simp only [asymptoticLipschitz, iInf_lt_iff]
  aesop

theorem upperSemicontinuous_asymptoticLipschitz (f : X → ℝ) :
    UpperSemicontinuous (asymptoticLipschitz f) := by
  intro x c hc
  obtain ⟨r, hr, K, hK, hKc⟩ := asymptoticLipschitz_lt_iff.mp hc
  filter_upwards [Metric.ball_mem_nhds x (half_pos hr)] with y hy
  apply (asymptoticLipschitz_le_of_lipschitzOn (half_pos hr) (hK.mono ?_)).trans_lt hKc
  intro z hz
  simp only [mem_ball] at hy hz ⊢
  exact (dist_triangle z y x).trans_lt (by linarith)

theorem measurable_asymptoticLipschitz [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : X → ℝ) : Measurable (asymptoticLipschitz f) :=
  (upperSemicontinuous_asymptoticLipschitz f).measurable

theorem asymptoticLipschitz_le {f : X → ℝ} {K : ℝ≥0} (h : LipschitzWith K f) (x : X) :
    asymptoticLipschitz f x ≤ K :=
  asymptoticLipschitz_le_of_lipschitzOn zero_lt_one h.lipschitzOnWith

@[simp] theorem asymptoticLipschitz_const (c : ℝ) (x : X) :
    asymptoticLipschitz (fun _ : X => c) x = 0 :=
  le_antisymm (asymptoticLipschitz_le (LipschitzWith.const c) x) bot_le
end Metric
