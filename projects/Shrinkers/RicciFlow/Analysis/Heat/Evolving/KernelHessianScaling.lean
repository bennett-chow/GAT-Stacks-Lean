/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureScaling
import RicciFlow.Geometry.Operator.Hessian.Scaling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Exact parabolic invariance of conjugate Hessian energy

Coordinates scale in length, their Hessian square scales inversely to
time, and the time integral cancels that factor. No flow or kernel law
is required for this identity between the actual rescaled objects.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Geometry.Connection DifferentialGeometry.Tensor0SBundle
open scoped Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving
open Pseudolocality

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The time-integrated conjugate Hessian square is unchanged under
parabolic rescaling of the metric, kernel, time band and coordinate.
Arbitrary time ordering and totalized integrals are included. -/
theorem conjugate_hessian_energy_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M) (u : ℝ → M → ℝ)
    {c : ℝ} (hc : 0 < c) (t₀ T s d : ℝ) (p : M) :
    (∫ t in (c * (s - t₀))..(c * (d - t₀)), ∫ x,
      normSq0S (rescaledMetricFamily g c hc t₀ t) x 2
        (hessTensorAt (rescaledMetricFamily g c hc t₀ t)
          (fun y => Real.sqrt c * u (t₀ + t / c) y) x)
      ∂conjugateKernelMeasure (rescaledMetricFamily g c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀) (c * (T - t₀)) p t) =
      ∫ t in s..d, ∫ x, normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
        ∂conjugateKernelMeasure g K T p t := by
  let F := fun t => ∫ x, normSq0S (g t) x 2 (hessTensorAt (g t) (u t) x)
    ∂conjugateKernelMeasure g K T p t
  have hmeasure (t : ℝ) :
      conjugateKernelMeasure (rescaledMetricFamily g c hc t₀)
        (rescaledKernel (Module.finrank ℝ E) K c t₀) (c * (T - t₀)) p t =
        conjugateKernelMeasure g K T p (t₀ + t / c) := by
    have he : c * (t₀ + t / c - t₀) = t := by
      rw [add_sub_cancel_left, mul_div_cancel₀ _ hc.ne']
    simpa only [he] using conjugateKernelMeasure_rescaled g K hc t₀ T (t₀ + t / c) p
  simp_rw [hmeasure, rescaledMetricFamily,
    normSq_hessTensorAt_scaleMetric_sqrt, integral_const_mul]
  change (∫ t in (c * (s - t₀))..(c * (d - t₀)), c⁻¹ * F (t₀ + t / c)) =
    ∫ t in s..d, F t
  rw [intervalIntegral.integral_const_mul]
  have he := intervalIntegral.inv_smul_integral_comp_div_add F c t₀
    (a := c * (s - t₀)) (b := c * (d - t₀))
  have hs : c * (s - t₀) / c + t₀ = s := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hd : c * (d - t₀) / c + t₀ = d := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  simpa only [smul_eq_mul, hs, hd, add_comm t₀] using he

end RicciFlow.Analysis.Heat.Evolving
