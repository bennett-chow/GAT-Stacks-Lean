/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Integration.DensityScaling
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts

/-! # Unscale the same negative density integral and backward-time ball -/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality RicciFlow.Geometry.Integration
open scoped Manifold ContDiff
namespace RicciFlow.Pseudolocality.Rigidity
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [SigmaCompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

omit [FiniteDimensional ℝ E] [T2Space M] [SigmaCompactSpace M] in
/-- The rescaled radius-sqrt-tau ball is exactly the original moving ball,
as sets on the same underlying manifold. -/
theorem rescaled_gap_ball_eq_original
    (g : ℝ → SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) (T tau : ℝ) (p : M) :
    riemannianBallOf (rescaledMetricFamily g c hc T (-tau)) p (Real.sqrt tau) =
      riemannianBallOf (g (T - tau / c)) p (Real.sqrt (tau / c)) := by
  have htime : T + -tau / c = T - tau / c := by ring
  have hr : Real.sqrt tau = Real.sqrt c * Real.sqrt (tau / c) := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  simp only [rescaledMetricFamily, htime]
  rw [hr, riemannianBallOf_scaleMetric]

/-- Exact ball-integral unscaling at backward time tau. The displayed density
scaling law is a distinct producer input; this theorem proves its geometric
and integral consequence using the shared actual rescaled metric definition. -/
theorem rescaled_ball_integral_eq_original
    (g : ℝ → SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) (T tau : ℝ)
    (p : M) (v vhat : M → ℝ)
    (hv : ∀ x, vhat x = c ^ (-(Module.finrank ℝ E : ℝ) / 2) * v x) :
    (∫ x in riemannianBallOf (rescaledMetricFamily g c hc T (-tau)) p (Real.sqrt tau),
      vhat x ∂riemannianVolumeMeasure (I := I) (M := M)
        (rescaledMetricFamily g c hc T (-tau))) =
    ∫ x in riemannianBallOf (g (T - tau / c)) p (Real.sqrt (tau / c)),
      v x ∂riemannianVolumeMeasure (I := I) (M := M) (g (T - tau / c)) := by
  have htime : T + -tau / c = T - tau / c := by ring
  have hr : Real.sqrt tau = Real.sqrt c * Real.sqrt (tau / c) := by
    rw [← Real.sqrt_mul hc.le, mul_div_cancel₀ _ hc.ne']
  simp only [rescaledMetricFamily, htime]
  rw [hr]
  simp_rw [hv]
  exact ballIntegral_inverse_volume_scaled_density (g (T - tau / c)) hc v p _

/-- The same beta survives unscaling to the actual original backward-time
ball, without selecting another density or adjusting the gap. -/
theorem original_ball_integral_le_of_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) {c : ℝ} (hc : 0 < c) (T tau : ℝ)
    (p : M) (v vhat : M → ℝ)
    (hv : ∀ x, vhat x = c ^ (-(Module.finrank ℝ E : ℝ) / 2) * v x)
    {beta : ℝ}
    (hgap : (∫ x in riemannianBallOf (rescaledMetricFamily g c hc T (-tau))
        p (Real.sqrt tau), vhat x ∂riemannianVolumeMeasure (I := I) (M := M)
          (rescaledMetricFamily g c hc T (-tau))) ≤ -beta) :
    (∫ x in riemannianBallOf (g (T - tau / c)) p (Real.sqrt (tau / c)),
      v x ∂riemannianVolumeMeasure (I := I) (M := M) (g (T - tau / c))) ≤ -beta := by
  rw [rescaled_ball_integral_eq_original g hc T tau p v vhat hv] at hgap
  exact hgap

end RicciFlow.Pseudolocality.Rigidity
