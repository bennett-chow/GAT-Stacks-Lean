/-
Copyright (c) 2026 Peng Lu. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Geometry.Comparison.NormedReferenceDoubling

/-! # Two actual reference-ball doublings at one fixed Ricci scale -/
noncomputable section
open Bundle Manifold Set MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open DifferentialGeometry.Geometry.Riemannian.VolumeComparison
open scoped Manifold ContDiff
namespace RicciFlow.Geometry.Comparison
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [I.Boundaryless] [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- One original local Ricci bound supplies both doubling steps from radius
`r` to radius `4*r`, with the same scale-independent geometric constant. -/
theorem reference_ball_two_step_doubling_real
    (q : SmoothRiemannianMetric I M) (o : M) (hn : 2 ≤ Module.finrank ℝ E)
    {κ H₀ r : ℝ} (hκ : 0 ≤ κ) (hH : 0 ≤ H₀) (hr : 0 < r) (hscale : (4 * r) ^ 2 ≤ H₀)
    (hRic : ricciBoundedBelowOn q (riemannianBallOf q o (4 * r)) (-κ)) :
    (riemannianVolumeMeasure I M q).real (riemannianBallOf q o (4 * r)) ≤
      doublingConstant (Module.finrank ℝ E) (κ * H₀) ^ 2 *
        (riemannianVolumeMeasure I M q).real (riemannianBallOf q o r) := by
  have h4 := reference_ball_uniform_doubling_real_normed q o hn hκ hH
    (by positivity : 0 < 4 * r) hscale hRic
  have h2 := reference_ball_uniform_doubling_real_normed q o hn hκ hH
    (by positivity : 0 < 2 * r) (show (2 * r) ^ 2 ≤ H₀ by nlinarith [sq_nonneg r])
    (ricciBoundedBelowOn_mono (riemannianBallOf_mono q o (by linarith : 2 * r ≤ 4 * r)) hRic)
  have half4 : (4 * r) / 2 = 2 * r := by ring
  have half2 : (2 * r) / 2 = r := by ring
  rw [half4] at h4
  rw [half2] at h2
  have he := h4.trans (mul_le_mul_of_nonneg_left h2
    (doublingConstant_pos _ _ hn (mul_nonneg hκ hH)).le)
  simpa only [pow_two, mul_assoc] using he

end RicciFlow.Geometry.Comparison
