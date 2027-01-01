/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeMetricSequence

/-! # Metric comparison from a finite gauge budget

A bound on the finite sum through the present stage suffices. There is no
summability or future convergence hypothesis, so the estimate is available
while constructing an iteration by induction.
-/

noncomputable section
open Bundle Finset
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- A finite cumulative gauge budget gives a common two-sided quadratic
comparison with the original metric. No infinite recurrence is assumed closed. -/
theorem SmoothRiemannianMetric.gaugeMetric_sequence_comparison_of_sum_le
    (g : ℕ → SmoothRiemannianMetric I M)
    (φ : ℕ → ∀ x : M, TangentSpace I x ≃L[ℝ] TangentSpace I x)
    (hφ : ∀ n, ContMDiff I (I.prod 𝓘(ℝ, E →L[ℝ] E)) ∞
      (fun x => (⟨x, (φ n x).toContinuousLinearMap⟩ : TotalSpace (E →L[ℝ] E)
        (fun x => TangentSpace I x →L[ℝ] TangentSpace I x))))
    (hg : ∀ n, g (n + 1) = (g n).gaugeMetric (φ n) (hφ n))
    (δ : ℕ → ℝ) (hδ0 : ∀ n, 0 ≤ δ n) (hδ : ∀ n, δ n ≤ 1 / 2)
    (hsmall : ∀ n x v,
      Real.sqrt ((g n).inner x (φ n x v - v) (φ n x v - v)) ≤
        δ n * Real.sqrt ((g n).inner x v v))
    {n : ℕ} {η : ℝ} (hbudget : ∑ i ∈ range n, δ i ≤ η)
    (x : M) (v : TangentSpace I x) :
    (g 0).inner x v v ≤ Real.exp (4 * η) * (g n).inner x v v ∧
      (g n).inner x v v ≤ Real.exp (4 * η) * (g 0).inner x v v := by
  obtain ⟨hl, hu⟩ := SmoothRiemannianMetric.gaugeMetric_sequence_bounds
    g φ hφ hg δ hδ0 hδ hsmall n x v
  have hη : 0 ≤ η := (sum_nonneg fun i _ => hδ0 i).trans hbudget
  have hv := metric_inner_self_nonneg (g 0) x v
  constructor
  · have hlo : Real.exp (-4 * η) * (g 0).inner x v v ≤ (g n).inner x v v :=
      (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hv).trans hl
    have hh := mul_le_mul_of_nonneg_left hlo (Real.exp_pos (4 * η)).le
    rwa [← mul_assoc, ← Real.exp_add, show 4 * η + -4 * η = 0 by ring,
      Real.exp_zero, one_mul] at hh
  · exact hu.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith)) hv)

end DifferentialGeometry
