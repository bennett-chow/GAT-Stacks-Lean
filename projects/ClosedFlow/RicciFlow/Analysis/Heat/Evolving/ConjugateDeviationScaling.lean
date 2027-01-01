/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Heat.Evolving.KernelEvolutionScaling
import RicciFlow.Analysis.Heat.Evolving.KernelMeasureScaling
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-! # Exact parabolic scaling of the actual conjugate semigroup error

Only the semigroup deviation is transported, so the original physical
charge and its original derivative band need not be redefined or rescaled.
The identity holds even for a merely specified density and scalar family.
-/
set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The integrated actual conjugate semigroup error gains exactly the
positive time factor under parabolic scaling. No caloricity, density law,
time ordering or integrability assumption is needed for this identity. -/
theorem conjugate_deviation_band_rescaled
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    {c : ℝ} (hc : 0 < c) (t₀ T s v d : ℝ) (p : M) (U : ℝ → M → ℝ) :
    let G := rescaledMetricFamily g c hc t₀
    let L := rescaledKernel (Module.finrank ℝ E) K c t₀
    let V := fun t x => U (t₀ + t / c) x
    (∫ t in (c * (v - t₀))..(c * (d - t₀)), ∫ x,
      |V t x - kernelEvolution G L (c * (s - t₀)) (V (c * (s - t₀))) t x|
        ∂conjugateKernelMeasure G L (c * (T - t₀)) p t) =
      c * ∫ t in v..d, ∫ x, |U t x - kernelEvolution g K s (U s) t x|
        ∂conjugateKernelMeasure g K T p t := by
  let G := rescaledMetricFamily g c hc t₀
  let L := rescaledKernel (Module.finrank ℝ E) K c t₀
  let V := fun t x => U (t₀ + t / c) x
  let F := fun t => ∫ x,
    |V t x - kernelEvolution G L (c * (s - t₀)) (V (c * (s - t₀))) t x|
      ∂conjugateKernelMeasure G L (c * (T - t₀)) p t
  have htime (t : ℝ) : t₀ + c * (t - t₀) / c = t := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hV (t : ℝ) : V (c * (t - t₀)) = U t := by
    funext x
    dsimp only [V]
    rw [htime]
  have heq (t : ℝ) : F (c * (t - t₀)) =
      ∫ x, |U t x - kernelEvolution g K s (U s) t x|
        ∂conjugateKernelMeasure g K T p t := by
    dsimp only [F]
    rw [conjugateKernelMeasure_rescaled g K hc t₀ T t p, hV t, hV s]
    apply integral_congr_ae
    filter_upwards with x
    rw [kernelEvolution_rescaled g K hc t₀ s t (U s) x]
  have hchange := intervalIntegral.smul_integral_comp_mul_add
    (f := F) (a := v) (b := d) c (-c * t₀)
  have harg (t : ℝ) : c * t + -c * t₀ = c * (t - t₀) := by ring
  simp only [harg, smul_eq_mul] at hchange
  change (∫ t in (c * (v - t₀))..(c * (d - t₀)), F t) = _
  rw [← hchange]
  congr 1
  exact intervalIntegral.integral_congr (fun t _ => heq t)
end RicciFlow.Analysis.Heat.Evolving
