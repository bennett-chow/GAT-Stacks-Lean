/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import DifferentialGeometry.Geometry.Metric.Basic

/-! # Inverting the literal parabolic metric and kernel rescaling -/

set_option autoImplicit false
noncomputable section
open DifferentialGeometry
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving.Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The inverse metric/time rescaling recovers the original family,
as equality of metrics, not merely of an assumed associated distance. -/
theorem rescaledMetricFamily_inverse (g : ℝ → SmoothRiemannianMetric I M)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) :
    rescaledMetricFamily (rescaledMetricFamily g c hc t₀) c⁻¹ (inv_pos.mpr hc) (-c * t₀) =
      g := by
  have ht (t : ℝ) : t₀ + (-c * t₀ + t / c⁻¹) / c = t := by
    field_simp [hc.ne']
    ring
  funext t
  dsimp only [rescaledMetricFamily]
  rw [ht]
  apply SmoothRiemannianMetric.ext_inner
  intro x v w
  rw [scaleMetric_inv_mul]

/-- The inverse density/time rescaling recovers the original kernel
at all arguments, without positivity, equations or a time domain. -/
theorem rescaledKernel_inverse {X : Type*} (n : ℕ) (K : KernelFunction X)
    {c : ℝ} (hc : 0 < c) (t₀ : ℝ) :
    rescaledKernel n (rescaledKernel n K c t₀) c⁻¹ (-c * t₀) = K := by
  have ht (t : ℝ) : t₀ + (-c * t₀ + t / c⁻¹) / c = t := by
    field_simp [hc.ne']
    ring
  have hcoef : (c⁻¹) ^ (-(n : ℝ) / 2) * c ^ (-(n : ℝ) / 2) = 1 := by
    rw [Real.inv_rpow hc.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hc _).ne']
  funext x t y s
  simp only [rescaledKernel, ht, ← mul_assoc, hcoef, one_mul]

end RicciFlow.Analysis.Heat.Evolving.Pseudolocality
