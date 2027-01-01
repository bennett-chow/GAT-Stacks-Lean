/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Geometry.Connection.GaugeMetricSequence

/-! # Gauge changes measured in the original metric

The actual accumulated metric comparison converts the current-metric bound on
each change to the fixed original metric. Its loss is exp(3 eta), independent
of the iteration and the point. This is the reference-norm input for summable
continuous products, rather than an assumed uniform comparison of metrics.
-/

noncomputable section
open Bundle
open scoped Manifold ContDiff
namespace DifferentialGeometry
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- Summably small successive changes in the current metric give explicit
pointwise operator bounds in the fixed initial metric, uniformly in the stage. -/
theorem SmoothRiemannianMetric.gaugeMetric_sequence_reference_change_bound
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
    (hsum : Summable δ) {η : ℝ} (hη : ∑' i, δ i ≤ η)
    (n : ℕ) (x : M) (v : TangentSpace I x) :
    Real.sqrt ((g 0).inner x (φ n x v - v) (φ n x v - v)) ≤
      (Real.exp (3 * η) * δ n) * Real.sqrt ((g 0).inner x v v) := by
  have hb := SmoothRiemannianMetric.gaugeMetric_sequence_uniform_bounds
    g φ hφ hg δ hδ0 hδ hsmall hsum hη n x
  have hl := Real.sqrt_le_sqrt (hb (φ n x v - v)).1
  have hu := Real.sqrt_le_sqrt (hb v).2
  rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half] at hl
  rw [Real.sqrt_mul (Real.exp_pos _).le, ← Real.exp_half] at hu
  rw [show -4 * η / 2 = -2 * η by ring] at hl
  rw [show 2 * η / 2 = η by ring] at hu
  have he := mul_le_mul_of_nonneg_left
    (hl.trans ((hsmall n x v).trans (mul_le_mul_of_nonneg_left hu (hδ0 n))))
    (Real.exp_pos (2 * η)).le
  calc
    _ = Real.exp (2 * η) * (Real.exp (-2 * η) *
        Real.sqrt ((g 0).inner x (φ n x v - v) (φ n x v - v))) := by
      rw [← mul_assoc, ← Real.exp_add, show 2 * η + -2 * η = 0 by ring,
        Real.exp_zero, one_mul]
    _ ≤ Real.exp (2 * η) * (δ n * (Real.exp η * Real.sqrt ((g 0).inner x v v))) := he
    _ = _ := by
      rw [show 3 * η = 2 * η + η by ring, Real.exp_add]
      ring

end DifferentialGeometry
