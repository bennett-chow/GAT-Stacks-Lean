/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashTail

/-!
# Kernel integral outside an intermediate center ball

An earlier entropy-weighted bound for the actual kernel slice combines with
the proved center-complement entropy moment. The original reference time,
kernel, conjugate measure, and intermediate Riemannian ball remain the same.

This is the far-integral ingredient `eq_int_MB_u` in Bamler I,
arXiv:2008.07093v3, proof of `Thm_HK_Linfty_bound`. The earlier bootstrap
coefficient is an input; its eventual universal elimination is separate.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Variance
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [PreconnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- A prior kernel-slice bootstrap and the actual center entropy tail bound
control the far integral. No tail, moment, or gradient estimate is a caller
premise. Both original slab faces remain available; the center gap is positive. -/
theorem setIntegral_compl_kernel_le_of_entropy_bound
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t A : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r < t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y)
    (w : M) {B : ℝ} (hB : 0 ≤ B)
    (hbound : ∀ y, |K y r w s| ≤ B *
      Real.exp (-pointedNashEntropy S.family.metric K s r y))
    {x z : M} (hz : IsHnCenter S.family.metric K x t r z) (hA : 0 < A) :
    (∫ y in (riemannianBallOf (S.family.metric r) z
        (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - r)))))ᶜ,
      K y r w s ∂conjugateKernelMeasure S.family.metric K t x r) ≤
      B * Real.sqrt (A⁻¹) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x +
          2 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) := by
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let Ω := riemannianBallOf (S.family.metric r) z
    (Real.sqrt (A * (Hn (Module.finrank ℝ E) * (t - r))))
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt.le htb x
  have hu : Continuous (fun y => K y r w s) :=
    (hK.smooth.contMDiff_spatial has hsr (hrt.le.trans htb)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hiu : Integrable (fun y => K y r w s) ν :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hN := pointedNashEntropy_contMDiff hK has hsr (hrt.le.trans htb)
  have hiN : Integrable
      (fun y => Real.exp (-pointedNashEntropy S.family.metric K s r y)) ν :=
    (Real.continuous_exp.comp hN.continuous.neg).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hpoint (y : M) : K y r w s ≤ B *
      Real.exp (-pointedNashEntropy S.family.metric K s r y) := by
    simpa only [abs_of_pos (hK.positive s r has hsr (hrt.le.trans htb) y w)] using hbound y
  have htail := setIntegral_compl_exp_neg_pointedNashEntropy_le_of_isHnCenter
    S hS hK hg hflow hcarrier has hsr hrt htb hn Rmin hR hz hA
  calc
    (∫ y in Ωᶜ, K y r w s ∂ν) ≤
        ∫ y in Ωᶜ, B * Real.exp (-pointedNashEntropy S.family.metric K s r y) ∂ν :=
      integral_mono (hiu.mono_measure Measure.restrict_le_self)
        ((hiN.const_mul B).mono_measure Measure.restrict_le_self) hpoint
    _ = B * ∫ y in Ωᶜ,
        Real.exp (-pointedNashEntropy S.family.metric K s r y) ∂ν := by
      rw [integral_const_mul]
    _ ≤ B * (Real.sqrt (A⁻¹) *
        Real.exp (-pointedNashEntropy S.family.metric K s t x +
          2 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin))) :=
      mul_le_mul_of_nonneg_left htail hB
    _ = _ := by ring

end RicciFlow.Bamler.Entropy
