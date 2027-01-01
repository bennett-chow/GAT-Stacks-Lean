/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Entropy.NashUniform
import RicciFlow.Bamler.Entropy.NashMoments
import RicciFlow.MeasureTheory.Integral.L2Stability

/-!
# Entropy-normalized second moments of actual kernel columns

The universal kernel bound and the negative Nash entropy moment bound give
the second moment of an earlier column under a later conjugate probability.
Both quantities use the same kernel and original entropy reference time.
The observing measure may be the Dirac measure at the common-time endpoint.

This supplies the estimate `eq_int_u_squared` in the proof of
`Thm_HK_gradient_bound`, Bamler I, arXiv:2008.07093v3. The logarithmic-gradient
headline is a separate consumer; no pointwise Gaussian theorem is required.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Geometry.Curvature DifferentialGeometry.PDE.RicciFlow
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.HeatKernelBootstrap
open scoped Manifold ContDiff

namespace RicciFlow.Bamler.Entropy
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [I.Boundaryless] [T2Space M] [CompactSpace M] [ConnectedSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- The actual earlier kernel column has a universal entropy-normalized
second moment under the later conjugate probability. The original scalar
bound and entropy both refer to `s`; the endpoint `r = t` is included. -/
theorem integral_kernel_sq_le_entropy_normalized
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x w : M) :
    let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
      (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
    (∫ y, (K y r w s) ^ 2 ∂conjugateKernelMeasure S.family.metric K t x r) ≤
      B ^ 2 * Real.exp (-2 * pointedNashEntropy S.family.metric K s t x +
        4 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) := by
  let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
    (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
  let ν := conjugateKernelMeasure S.family.metric K t x r
  let := hK.isProbabilityMeasure_conjugate (has.trans hsr.le) hrt htb x
  have hB : 0 ≤ B := (div_pos
    (kernelBound_pos hn (le_max_left _ _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hsr) _)).le
  have hφ : Continuous (fun y => K y r w s) :=
    (hK.smooth.contMDiff_spatial has hsr (hrt.trans htb)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have hN := (pointedNashEntropy_contMDiff hK has hsr (hrt.trans htb)).continuous
  have hi₁ : Integrable (fun y => (K y r w s) ^ 2) ν :=
    (hφ.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi₂ : Integrable (fun y => B ^ 2 *
      Real.exp (-2 * pointedNashEntropy S.family.metric K s r y)) ν :=
    (continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul hN))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  have hb : (∫ y, (K y r w s) ^ 2 ∂ν) ≤
      B ^ 2 * ∫ y, Real.exp (-2 * pointedNashEntropy S.family.metric K s r y) ∂ν := by
    rw [← integral_const_mul]
    apply integral_mono hi₁ hi₂
    intro y
    have hk := kernel_le_entropy_normalized S hS hK hg hflow hcarrier
      has hsr (hrt.trans htb) hn Rmin hR y w
    have hh := (sq_le_sq₀ (hK.positive s r has hsr (hrt.trans htb) y w).le
      (mul_nonneg hB (Real.exp_pos _).le)).mpr hk
    rw [mul_pow] at hh
    have he : Real.exp (-pointedNashEntropy S.family.metric K s r y) ^ 2 =
        Real.exp (-2 * pointedNashEntropy S.family.metric K s r y) := by
      rw [pow_two, ← Real.exp_add]
      congr 1
      ring
    rwa [he] at hh
  have hm := integral_exp_neg_pointedNashEntropy_le S hS hK hg hflow hcarrier
    has hsr hrt htb hn Rmin hR x (p := 2) (by norm_num)
  have hm' := mul_le_mul_of_nonneg_left hm (sq_nonneg B)
  rw [show (t - r) * (2 : ℝ) ^ 2 = 4 * (t - r) by ring] at hm'
  exact hb.trans hm'

/-- The corresponding real `L²` norm bound, with its positive universal
coefficient and original-reference Nash weight. No caller second-moment
bound or strictly positive observing time gap is required. -/
theorem lpNorm_kernel_two_le_entropy_normalized
    {D : RealTimeInterval} (S : SolutionOn (I := I) (M := M) D) (hS : IsSolutionOn S)
    {a b s r t : ℝ} {K : KernelFunction M}
    (hK : IsEvolvingHeatKernel S.family.metric a b K)
    (hg : MetricFamilyLocallySmoothOn S.family.metric a b)
    (hflow : Ioo a b ⊆ D.regular) (hcarrier : Icc a b ⊆ D.carrier)
    (has : a ≤ s) (hsr : s < r) (hrt : r ≤ t) (htb : t ≤ b)
    (hn : 0 < Module.finrank ℝ E) (Rmin : ℝ)
    (hR : ∀ y, Rmin ≤ metricScalarAt (S.family.metric s) y) (x w : M) :
    let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
      (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
    lpNorm (fun y => K y r w s) 2 (conjugateKernelMeasure S.family.metric K t x r) ≤
      B * Real.exp (-pointedNashEntropy S.family.metric K s t x +
        2 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) := by
  let B := kernelBound (Module.finrank ℝ E) (max 0 (-Rmin * (r - s))) /
    (r - s) ^ ((Module.finrank ℝ E : ℝ) / 2)
  let F := -pointedNashEntropy S.family.metric K s t x +
    2 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)
  have hB : 0 ≤ B := (div_pos
    (kernelBound_pos hn (le_max_left _ _))
    (Real.rpow_pos_of_pos (sub_pos.mpr hsr) _)).le
  have hφ : Continuous (fun y => K y r w s) :=
    (hK.smooth.contMDiff_spatial has hsr (hrt.trans htb)).continuous.comp
      (continuous_id.prodMk continuous_const)
  have he : Real.exp F ^ 2 =
      Real.exp (-2 * pointedNashEntropy S.family.metric K s t x +
        4 * (t - r) * ((Module.finrank ℝ E : ℝ) / (2 * (r - s)) - Rmin)) := by
    rw [pow_two, ← Real.exp_add]
    congr 1
    dsimp only [F]
    ring
  apply (sq_le_sq₀ lpNorm_nonneg (mul_nonneg hB (Real.exp_pos F).le)).mp
  rw [lpNorm_two_sq_eq_integral_sq hφ.aestronglyMeasurable, mul_pow, he]
  exact integral_kernel_sq_le_entropy_normalized S hS hK hg hflow hcarrier
    has hsr hrt htb hn Rmin hR x w

end RicciFlow.Bamler.Entropy
