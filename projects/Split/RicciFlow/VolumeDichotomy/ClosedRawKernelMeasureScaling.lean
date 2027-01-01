/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.VolumeDichotomy.TangentClosedRescaling
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Scaling

/-! # Exact conjugate-measure identity under parabolic scaling

Adapted from pinned BamlerStructure Analysis/Heat/Evolving/KernelMeasureScaling.lean;
its separate module is not exposed by this workspace's prepared namespace.

The existing rescaled metric and density are used literally. This identity
does not assert that the rescaled density satisfies the heat-kernel contract.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace RicciFlow.VolumeDichotomy
open RicciFlow.Analysis.Heat.Evolving

open RicciFlow.Analysis.Heat.Evolving.Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Parabolic scaling leaves the actual conjugate measure unchanged at
corresponding times, including the equal-time Dirac measure. No equation,
regularity, positivity or time-order hypothesis on the density is needed. -/
theorem closed_conjugateKernelMeasure_rescaled_raw
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {c : ℝ} (hc : 0 < c) (t₀ T s : ℝ) (p : M) :
    conjugateKernelMeasure (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (T - t₀)) p (c * (s - t₀)) = conjugateKernelMeasure g K T p s := by
  by_cases hst : s = T
  · subst s
    rw [conjugateKernelMeasure_self, conjugateKernelMeasure_self]
  have hst' : c * (s - t₀) ≠ c * (T - t₀) := by
    intro hh
    have hdifference := mul_left_cancel₀ hc.ne' hh
    exact hst (by linarith only [hdifference])
  have ht (t : ℝ) : t₀ + c * (t - t₀) / c = t := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  let n := Module.finrank ℝ E
  have hvol : sliceVolume (rescaledMetricFamily g c hc t₀) (c * (s - t₀)) =
      ENNReal.ofReal (Real.sqrt c) ^ n • sliceVolume g s := by
    simp only [sliceVolume, rescaledMetricFamily, ht]
    exact volume_scaleMetric c hc (g s)
  have hd : (fun y => ENNReal.ofReal
      (rescaledKernel n K c t₀ p (c * (T - t₀)) y (c * (s - t₀)))) =
      ENNReal.ofReal (c ^ (-(n : ℝ) / 2)) • (fun y => ENNReal.ofReal (K p T y s)) := by
    funext y
    simp only [rescaledKernel, ht, Pi.smul_apply, smul_eq_mul,
      ENNReal.ofReal_mul (Real.rpow_pos_of_pos hc _).le]
  have hsqrt : (Real.sqrt c) ^ n = c ^ ((n : ℝ) / 2) := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    congr 1
    ring
  have hcancel : (Real.sqrt c) ^ n * c ^ (-(n : ℝ) / 2) = 1 := by
    rw [hsqrt, ← Real.rpow_add hc]
    rw [show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]
  rw [conjugateKernelMeasure, ite_eq_right hst', conjugateKernelMeasure, ite_eq_right hst,
    hvol, withDensity_smul_measure, hd,
    withDensity_smul' _ _ ENNReal.ofReal_ne_top, smul_smul,
    ← ENNReal.ofReal_pow (Real.sqrt_nonneg c),
    ← ENNReal.ofReal_mul (pow_nonneg (Real.sqrt_nonneg c) n), hcancel,
    ENNReal.ofReal_one, one_smul]

end RicciFlow.VolumeDichotomy
