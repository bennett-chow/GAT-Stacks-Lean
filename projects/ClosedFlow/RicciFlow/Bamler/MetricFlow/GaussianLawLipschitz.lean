/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianCalculus
import RicciFlow.MeasureTheory.WassersteinOne.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Lipschitz preservation and dual `W₁` contraction from the Gaussian law alone

Bamler, *Compactness theory of the space of super Ricci flows*, Inventiones 2023
(arXiv 2008.09298v2), Proposition `Prop_gradient_HF`(b): heat evolution preserves Lipschitz
constants. The journal applies the Gaussian law to `½ + εu` and lets `ε → 0`. Here the law is
applied to `Φ(εu)`, the derivative at `ε = 0` is taken by dominated convergence, and the
statements are made for a single Markov kernel. Neither a metric flow nor completeness of any
space is assumed:
* `lipschitzWith_integral_gaussianProfile_of_gaussianLaw`: a kernel with the positive-parameter
  Gaussian law (journal Lemma 3.3 form) for one elapsed time `D` maps the profile transform of a
  `K`-Lipschitz function to a `gaussianSlope * K`-Lipschitz function;
* `lipschitzWith_integral_of_gaussianLaw`: such a Markov kernel preserves every Lipschitz
  constant, including zero, of integrable data;
* `Kernel.wassersteinOne_le_edist_of_lipschitzWith_integral`: a Markov kernel preserving
  `1`-Lipschitz bounded continuous data is `1`-Lipschitz into the bounded-test Wasserstein
  distance.

The `MetricFlow` statements `MetricFlow.lipschitzWith_heat_gaussianProfile`,
`MetricFlow.lipschitzWith_heat_of_pos`, `MetricFlow.lipschitzWith_heat`
(`MetricFlow/Lipschitz.lean`) and `MetricFlow.wassersteinOne_kernel_le_edist`
(`MetricFlow/DualTransport.lean`) are the special cases for the kernels of a metric flow. They
are proved there separately; this file does not import them.
-/

open MeasureTheory ProbabilityTheory Set Function Filter Metric
open scoped ENNReal NNReal Topology BoundedContinuousFunction

namespace Bamler

variable {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [PseudoMetricSpace Z] [MeasurableSpace Z]

/-- A kernel with the positive-parameter Gaussian law for elapsed time `D` maps the profile
transform of a `K`-Lipschitz function to a `gaussianSlope * K`-Lipschitz function. The metric-flow
case is `MetricFlow.lipschitzWith_heat_gaussianProfile`. -/
theorem lipschitzWith_integral_gaussianProfile_of_gaussianLaw (κ : Kernel X Z) (D : ℝ≥0)
    (hκ : ∀ T : ℝ≥0, 0 < T → ∀ f : Z → ℝ, LipschitzWith (NNReal.sqrt T)⁻¹ f →
      ∃ g : X → ℝ, LipschitzWith (NNReal.sqrt (D + T))⁻¹ g ∧
        ∀ x, (∫ z, gaussianProfile (f z) ∂κ x) = gaussianProfile (g x))
    {K : ℝ≥0} (hK : 0 < K) (u : Z → ℝ) (hu : LipschitzWith K u) :
    LipschitzWith (gaussianSlope * K) (fun x => ∫ z, gaussianProfile (u z) ∂κ x) := by
  have hi : LipschitzWith (NNReal.sqrt (K⁻¹ ^ 2))⁻¹ u := by
    simpa only [NNReal.sqrt_sq, inv_inv] using hu
  obtain ⟨g, hg, heq⟩ := hκ (K⁻¹ ^ 2) (pow_pos (inv_pos.mpr hK) 2) u hi
  have hroot : K⁻¹ ≤ NNReal.sqrt (D + K⁻¹ ^ 2) := by
    calc
      K⁻¹ = NNReal.sqrt (K⁻¹ ^ 2) := (NNReal.sqrt_sq _).symm
      _ ≤ NNReal.sqrt (D + K⁻¹ ^ 2) := NNReal.sqrt_le_sqrt.mpr le_add_self
  have hinv : (NNReal.sqrt (D + K⁻¹ ^ 2))⁻¹ ≤ K := by
    calc
      _ ≤ (K⁻¹)⁻¹ := (inv_le_inv₀ (lt_of_lt_of_le (inv_pos.mpr hK) hroot)
        (inv_pos.mpr hK)).mpr hroot
      _ = K := inv_inv K
  have h := (lipschitzWith_gaussianProfile.comp hg).weaken
    (mul_le_mul_of_nonneg_left hinv (show 0 ≤ gaussianSlope from bot_le))
  simpa only [Function.comp_def, ← heq] using h

/-- A Markov kernel with the positive-parameter Gaussian law for elapsed time `D` preserves every
Lipschitz constant of integrable data. For `L > 0` the proof differentiates `ε ↦ ∫ Φ(ε u)` at
`ε = 0`; for `L = 0` the data are constant. No completeness and no boundedness of `u` is used.
The metric-flow cases are `MetricFlow.lipschitzWith_heat_of_pos` and
`MetricFlow.lipschitzWith_heat`. -/
theorem lipschitzWith_integral_of_gaussianLaw [OpensMeasurableSpace Z]
    (κ : Kernel X Z) [IsMarkovKernel κ] (D : ℝ≥0)
    (hκ : ∀ T : ℝ≥0, 0 < T → ∀ f : Z → ℝ, LipschitzWith (NNReal.sqrt T)⁻¹ f →
      ∃ g : X → ℝ, LipschitzWith (NNReal.sqrt (D + T))⁻¹ g ∧
        ∀ x, (∫ z, gaussianProfile (f z) ∂κ x) = gaussianProfile (g x))
    {L : ℝ≥0} (u : Z → ℝ) (hu : LipschitzWith L u) (hi : ∀ x, Integrable u (κ x)) :
    LipschitzWith L (fun x => ∫ z, u z ∂κ x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rcases (show 0 ≤ L from bot_le).eq_or_lt with hL | hL
  · obtain ⟨z, _⟩ := (Eventually.of_forall (fun _ : Z => True.intro) :
      ∀ᵐ _ ∂κ x, True).exists
    have hconst (w : Z) : u w = u z := by
      have hh := hu.dist_le_mul w z
      rw [← hL] at hh
      simpa using hh
    simpa [hconst] using mul_nonneg L.property (dist_nonneg : 0 ≤ dist x y)
  have hd := (hasDerivAt_integral_gaussianProfile_mul_zero (κ x) u
    hu.continuous.measurable (hi x)).sub
    (hasDerivAt_integral_gaussianProfile_mul_zero (κ y) u hu.continuous.measurable (hi y))
  have hlim := (hd.tendsto_slope_zero.mono_left
    (nhdsWithin_mono (0 : ℝ)
      (show Ioi (0 : ℝ) ⊆ {0}ᶜ from fun ε hε => ne_of_gt hε))).norm
  have hb : ∀ᶠ ε : ℝ in 𝓝[>] 0,
      ‖ε⁻¹ * ((∫ z, gaussianProfile (ε * u z) ∂κ x) -
        (∫ z, gaussianProfile (ε * u z) ∂κ y))‖ ≤
        (gaussianSlope : ℝ) * (L : ℝ) * dist x y := by
    filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : 0 < ε := hε
    have hK : 0 < ε.toNNReal * L := mul_pos (Real.toNNReal_pos.mpr hε') hL
    have hscaled : LipschitzWith (ε.toNNReal * L) (fun z => ε * u z) := by
      apply LipschitzWith.of_dist_le_mul
      intro a b
      have hh := mul_le_mul_of_nonneg_left (hu.dist_le_mul a b) hε'.le
      simpa only [Real.dist_eq, ← mul_sub, abs_mul, abs_of_pos hε',
        NNReal.coe_mul, Real.coe_toNNReal ε hε'.le, mul_assoc] using hh
    have hh := (lipschitzWith_integral_gaussianProfile_of_gaussianLaw κ D hκ hK _
      hscaled).dist_le_mul x y
    rw [NNReal.coe_mul, NNReal.coe_mul, Real.coe_toNNReal ε hε'.le] at hh
    rw [norm_mul, Real.norm_eq_abs, abs_inv, abs_of_pos hε']
    apply (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hε'.le)).trans_eq
    field_simp
  have hbound := le_of_tendsto (by simpa [smul_eq_mul] using hlim) hb
  have hc : 0 < (gaussianSlope : ℝ) := gaussianSlope_pos
  have hout : (gaussianSlope : ℝ) * |(∫ z, u z ∂κ x) - (∫ z, u z ∂κ y)| ≤
      (gaussianSlope : ℝ) * ((L : ℝ) * dist x y) := by
    simpa only [← mul_sub, norm_mul, Real.norm_eq_abs, abs_mul, abs_of_pos hc, mul_assoc]
      using hbound
  simpa only [Real.dist_eq] using (mul_le_mul_iff_right₀ hc).mp hout

end Bamler

namespace ProbabilityTheory.Kernel

variable {X Z : Type*} [PseudoMetricSpace X] [MeasurableSpace X]
  [PseudoMetricSpace Z] [MeasurableSpace Z]

/-- A Markov kernel mapping bounded continuous `1`-Lipschitz data to `1`-Lipschitz functions is
`1`-Lipschitz into the bounded-test Wasserstein distance; infinite first moments are allowed. The
metric-flow case is `MetricFlow.wassersteinOne_kernel_le_edist`. -/
theorem wassersteinOne_le_edist_of_lipschitzWith_integral (κ : Kernel X Z) [IsMarkovKernel κ]
    (hκ : ∀ f : Z →ᵇ ℝ, LipschitzWith 1 f → LipschitzWith 1 fun x => ∫ z, f z ∂κ x)
    (x y : X) :
    ProbabilityMeasure.wassersteinOne (κ x).toProbabilityMeasure (κ y).toProbabilityMeasure ≤
      edist x y := by
  apply (ProbabilityMeasure.wassersteinOne_le_iff _ _ _).mpr
  intro f hf
  calc
    _ ≤ edist (∫ z, f z ∂κ x) (∫ z, f z ∂κ y) := by
      rw [edist_dist, Real.dist_eq]
      exact ENNReal.ofReal_le_ofReal (le_abs_self _)
    _ ≤ edist x y := by simpa using hκ f hf x y

end ProbabilityTheory.Kernel
