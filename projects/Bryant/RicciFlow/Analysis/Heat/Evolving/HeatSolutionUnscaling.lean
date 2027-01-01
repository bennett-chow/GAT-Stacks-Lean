/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.HeatSolutionScaling
import RicciFlow.Analysis.Heat.Evolving.KernelScalingInverse

/-! # Inverting parabolic scaling of the actual finite-C2 heat-solution class

Apply the existing forward scaling theorem with the inverse scale and use
literal metric-family equality. Both closed continuity faces, the interior
finite-C2 equation and the original initial value are preserved.
-/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Pull back an actual rescaled heat solution without strengthening its
finite spatial regularity or changing the initial data. -/
theorem IsHeatSolution.unscaled
    {g : ℝ → SmoothRiemannianMetric I M} {a b : ℝ}
    {φ : M → ℝ} {u : ℝ → M → ℝ} {c : ℝ} (hc : 0 < c) (t₀ : ℝ)
    (hu : IsHeatSolution (rescaledMetricFamily g c hc t₀)
      (c * (a - t₀)) (c * (b - t₀)) φ u) :
    IsHeatSolution g a b φ (fun t x => u (c * (t - t₀)) x) := by
  have h := hu.rescaled (inv_pos.mpr hc) (-c * t₀)
  rw [rescaledMetricFamily_inverse] at h
  have he (r : ℝ) : c⁻¹ * (c * (r - t₀) - -c * t₀) = r := by
    field_simp
    ring
  have ht (t : ℝ) : -c * t₀ + t / c⁻¹ = c * (t - t₀) := by
    simp only [div_inv_eq_mul]
    ring
  simpa only [he, ht] using h

end RicciFlow.Analysis.Heat.Evolving
