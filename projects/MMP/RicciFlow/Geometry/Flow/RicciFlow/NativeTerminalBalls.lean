/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Flow.RicciFlow.NativeIntrinsicLimit

/-! # Physical ball lower bounds for sampling -/
noncomputable section
open DifferentialGeometry.Geometry.Operator DifferentialGeometry.Geometry.VectorField
open Bundle Manifold Set Filter MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.L2 DifferentialGeometry.Integral.Measure
open DifferentialGeometry.CheegerGromovCompactness
open DifferentialGeometry.Analysis.Sobolev DifferentialGeometry.Geometry.Curvature
open DifferentialGeometry.Analysis.Parabolic.TimeSobolev
open DifferentialGeometry.Analysis.Parabolic.TensorSpectral
open scoped BoundedContinuousFunction ENNReal Manifold ContDiff Topology InnerProductSpace NNReal
namespace DifferentialGeometry.PDE.RicciFlow

open UniformSpace

/-- Pull back a real power estimate on the pushforward volume to
the original balls. One coefficient works for all larger integer powers. -/
def nativeTerminalBallsContract : Prop :=
  ∀ {G : Type*} [PseudoMetricSpace G] [MeasurableSpace G] [BorelSpace G]
      (μ : Measure G) [IsFiniteMeasure μ] (c d : ℝ), 0 < c →
    let : MeasurableSpace (Completion G) := borel _
    let ν := μ.map (fun x : G => (x : Completion G))
    (∀ y : Completion G, ∀ r : ℝ, 0 < r → r ≤ 1 →
      ENNReal.ofReal (c * Real.rpow r d) ≤ ν (Metric.eball y (ENNReal.ofReal r))) →
    ∀ Q : ℕ, d ≤ (Q : ℝ) → ∀ x : G, ∀ r : ℝ, 0 < r → r ≤ 1 →
      c * r ^ Q ≤ μ.real (Metric.ball x r)

/-- At a regular center the inverse image of the completion ball is
the physical ball. Larger powers give smaller lower bounds on (0,1]. -/
theorem native_terminal_balls : nativeTerminalBallsContract := by
  intro G _ _ _ μ _ c d hc m ν h Q hQ x r hr hr'
  let : BorelSpace (Completion G) := ⟨rfl⟩
  have hpre : (fun y : G => (y : Completion G)) ⁻¹' Metric.ball (x : Completion G) r =
      Metric.ball x r := by
    ext y
    simp only [mem_preimage, Metric.mem_ball, Completion.dist_eq]
  have hb := h x r hr hr'
  unfold ν at hb
  rw [Metric.eball_ofReal, Measure.map_apply (Completion.continuous_coe G).measurable
    Metric.isOpen_ball.measurableSet, hpre] at hb
  change ENNReal.ofReal (c * r ^ d) ≤ μ (Metric.ball x r) at hb
  have ht := ENNReal.toReal_mono (measure_ne_top _ _) hb
  rw [ENNReal.toReal_ofReal (mul_nonneg hc.le (Real.rpow_nonneg hr.le d))] at ht
  have hp := Real.rpow_le_rpow_of_exponent_ge hr hr' hQ
  rw [Real.rpow_natCast] at hp
  exact (mul_le_mul_of_nonneg_left hp hc.le).trans ht

end DifferentialGeometry.PDE.RicciFlow
end
