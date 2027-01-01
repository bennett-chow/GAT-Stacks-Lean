/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashBasepoint
import RicciFlow.Analysis.Heat.Evolving.PseudolocalityContracts
import RicciFlow.Analysis.Integration.Measure.MetricScaling

/-! # Parabolic invariance of the actual pointed potential and Nash entropy

The entropy proof uses the original kernel's mass and actual density
integral. It does not require a separately constructed rescaled kernel.
-/

set_option autoImplicit false
noncomputable section
open MeasureTheory DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Analysis.Heat.Evolving.Pseudolocality
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

omit [FiniteDimensional ℝ E] in
/-- The additive logarithmic potential is invariant at a strict backward
time gap where the density is nonzero. This qualification is necessary
for the total real logarithm at zero; no kernel equation is needed. -/
theorem kernelPotential_rescaled (g : ℝ → SmoothRiemannianMetric I M)
    (K : KernelFunction M) {c s t : ℝ} (hc : 0 < c) (hst : s < t)
    (t₀ : ℝ) (x y : M) (hK : K x t y s ≠ 0) :
    kernelPotential (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (s - t₀)) (c * (t - t₀)) x y = kernelPotential g K s t x y := by
  have htime (r : ℝ) : t₀ + c * (r - t₀) / c = r := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hgap : 4 * Real.pi * (c * (t - t₀) - c * (s - t₀)) =
      c * (4 * Real.pi * (t - s)) := by ring
  have hnormal : 4 * Real.pi * (t - s) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hst)).ne'
  simp only [kernelPotential, rescaledKernel, htime, hgap,
    Real.log_mul (Real.rpow_pos_of_pos hc _).ne' hK,
    Real.log_rpow hc, Real.log_mul hc.ne' hnormal]
  ring

variable [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual density definition of pointed Nash entropy is invariant
under parabolic scaling. Only the original kernel contract is used;
connectedness, positive dimension, boundarylessness, metric-family
regularity and a Ricci equation are unnecessary. -/
theorem pointedNashEntropy_rescaled
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b c s t : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s) (hst : s < t) (htb : t ≤ b)
    (hc : 0 < c) (t₀ : ℝ) (x : M) :
    pointedNashEntropy (rescaledMetricFamily g c hc t₀)
      (rescaledKernel (Module.finrank ℝ E) K c t₀)
      (c * (s - t₀)) (c * (t - t₀)) x = pointedNashEntropy g K s t x := by
  let n := (Module.finrank ℝ E : ℝ)
  let A := c ^ (-n / 2)
  have hA : 0 < A := Real.rpow_pos_of_pos hc _
  have htime (r : ℝ) : t₀ + c * (r - t₀) / c = r := by
    rw [mul_div_cancel_left₀ _ hc.ne']
    ring
  have hkc : Continuous (fun y => K x t y s) :=
    (hK.smooth.contMDiff_spatial has hst htb).continuous.comp
      (continuous_const.prodMk continuous_id)
  let : IsFiniteMeasure (sliceVolume g s) :=
    riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)
  have hki : Integrable (fun y => K x t y s) (sliceVolume g s) :=
    hkc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hei : Integrable (fun y => K x t y s * Real.log (K x t y s))
      (sliceVolume g s) := by
    have hc := hkc.mul (hkc.log (fun y => (hK.positive s t has hst htb x y).ne'))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ y, (A * K x t y s) * Real.log (A * K x t y s)
      ∂riemannianVolumeMeasure I M (scaleMetric c hc (g s))) =
        Real.log A + ∫ y, K x t y s * Real.log (K x t y s) ∂sliceVolume g s := by
    have hfun : (fun y => (A * K x t y s) * Real.log (A * K x t y s)) =
        (fun y => A * (Real.log A * K x t y s + K x t y s * Real.log (K x t y s))) := by
      funext y
      rw [Real.log_mul hA.ne' (hK.positive s t has hst htb x y).ne']
      ring
    rw [hfun, integral_scaleMetric_density (g s) hc]
    change (∫ y, Real.log A * K x t y s + K x t y s * Real.log (K x t y s)
      ∂sliceVolume g s) = _
    rw [integral_add (hki.const_mul _) hei, integral_const_mul,
      hK.mass s t has hst htb x, mul_one]
  have hgap : 4 * Real.pi * (c * (t - t₀) - c * (s - t₀)) =
      c * (4 * Real.pi * (t - s)) := by ring
  have hnormal : 4 * Real.pi * (t - s) ≠ 0 :=
    (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hst)).ne'
  simp only [pointedNashEntropy, rescaledKernel, rescaledMetricFamily, sliceVolume, htime]
  change -(∫ y, (A * K x t y s) * Real.log (A * K x t y s)
      ∂riemannianVolumeMeasure I M (scaleMetric c hc (g s))) -
      n / 2 * Real.log (4 * Real.pi * (c * (t - t₀) - c * (s - t₀))) - n / 2 = _
  rw [he, hgap, Real.log_mul hc.ne' hnormal, show Real.log A = (-n / 2) * Real.log c from
    Real.log_rpow hc _]
  dsimp only [n, sliceVolume]
  ring

end RicciFlow.Bamler.Entropy
