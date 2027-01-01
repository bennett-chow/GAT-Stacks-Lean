/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu, Bennett Chow (Codex-assisted)
-/
import DifferentialGeometry.Analysis.Integration.Measure.Riemannian.Properties
import DifferentialGeometry.Analysis.Integration.Measure.VolumeDensity
import Mathlib.MeasureTheory.Function.AEEqOfLIntegral
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! # From measure domination to the physical density on the common open

Both densities are continuous at every point of the common regular locus.
The exceptional divisor is absent here, so no bound on the value there
is used in taking a logarithm.
-/

open MeasureTheory DifferentialGeometry DifferentialGeometry.Integral.Measure
open scoped Manifold ContDiff ENNReal

namespace MMPCheck.Projective

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [T2Space M] [SigmaCompactSpace M]

private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The same fixed multiple as in the measure bound gives the upper speed
input for the normalized volume on a resolution. -/
theorem outgoing_density_of_domination (h g : SmoothRiemannianMetric I M)
    (W : M → ℝ) (hw : Continuous W) (hp : ∀ x, 0 < W x)
    (c : ℝ) (hc : 0 < c)
    (hdom : riemannianVolumeMeasure I M g ≤ ENNReal.ofReal c •
      (riemannianVolumeMeasure I M h).withDensity (fun x => ENNReal.ofReal (W x))) :
    ∀ x, 2 * Real.log (riemannianVolumeDensity h g x / W x) ≤ 2 * Real.log c := by
  let μ := riemannianVolumeMeasure I M h
  let d := riemannianVolumeDensity h g
  have : SigmaFinite μ := riemannianVolumeMeasure_sigmaFinite h
  have : μ.IsOpenPosMeasure := riemannianVolumeMeasure_isOpenPosMeasure h
  have hd : Continuous d := (riemannianVolumeDensity_contMDiff h g).continuous
  rw [riemannianVolumeMeasure_eq_withDensity h g,
    ← withDensity_smul' _ _ ENNReal.ofReal_ne_top] at hdom
  have hae : (fun x => ENNReal.ofReal (d x)) ≤ᵐ[μ]
      ENNReal.ofReal c • (fun x => ENNReal.ofReal (W x)) := by
    apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite
      (ENNReal.measurable_ofReal.comp hd.measurable)
    intro s hs _
    have hh := hdom s
    rw [withDensity_apply _ hs, withDensity_apply _ hs] at hh
    exact hh
  have hr : ∀ᵐ x ∂μ, d x ≤ c * W x := by
    filter_upwards [hae] with x hx
    change ENNReal.ofReal (d x) ≤ ENNReal.ofReal c * ENNReal.ofReal (W x) at hx
    rw [← ENNReal.ofReal_mul hc.le] at hx
    have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hx
    rw [ENNReal.toReal_ofReal (riemannianVolumeDensity_pos h g x).le,
      ENNReal.toReal_ofReal (mul_pos hc (hp x)).le] at he
    exact he
  have hcl : IsClosed {x | d x ≤ c * W x} := isClosed_le hd (continuous_const.mul hw)
  intro x
  have hx : d x ≤ c * W x := hcl.closure_subset (Measure.dense_of_ae hr x)
  exact mul_le_mul_of_nonneg_left (Real.log_le_log
    (div_pos (riemannianVolumeDensity_pos h g x) (hp x))
    ((div_le_iff₀ (hp x)).mpr hx)) zero_le_two

end MMPCheck.Projective
