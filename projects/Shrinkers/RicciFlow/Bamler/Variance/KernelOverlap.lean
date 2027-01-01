/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.Variance.CenterTransport
import RicciFlow.MeasureTheory.Integral.DensityOverlap

/-! # Kernel overlap controls center and Wasserstein distances

The actual second moments give the final step of Bamler III
`Prop_dist_expansion_almost_ss` directly, without a ball-tail decomposition.
No Ricci-flow equation, entropy, or selfsimilarity is needed for this step.
-/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Bamler.Variance
open scoped Topology Manifold ContDiff

namespace RicciFlow.Analysis.Heat.Evolving

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩
private local instance volumeFinite (g : ℝ → SmoothRiemannianMetric I M) (s : ℝ) :
    IsFiniteMeasure (sliceVolume g s) :=
  riemannianVolumeMeasure_isFiniteMeasure_of_compactSpace (g s)

/-- Exchanging two actual conjugate kernels at one earlier time introduces
no ratio of time scales, even for an arbitrary signed test. -/
theorem IsEvolvingHeatKernel.integral_mul_kernel_swap
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T₀ T₁ : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hs₀ : s < T₀) (h₀b : T₀ ≤ b) (hs₁ : s < T₁) (h₁b : T₁ ≤ b)
    (p q : M) (f : M → ℝ) :
    (∫ x, f x * K p T₀ x s ∂conjugateKernelMeasure g K T₁ q s) =
      ∫ x, f x * K q T₁ x s ∂conjugateKernelMeasure g K T₀ p s := by
  have hu : Continuous (fun x => K p T₀ x s) :=
    (hK.smooth.contMDiff_spatial has hs₀ h₀b).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hv : Continuous (fun x => K q T₁ x s) :=
    (hK.smooth.contMDiff_spatial has hs₁ h₁b).continuous.comp
      (continuous_const.prodMk continuous_id)
  rw [conjugateKernelMeasure_of_lt g K hs₁, conjugateKernelMeasure_of_lt g K hs₀]
  exact integral_mul_density_swap (u := fun x => K p T₀ x s)
    (v := fun x => K q T₁ x s) hu.aemeasurable hv.aemeasurable
    (Eventually.of_forall fun x => (hK.positive s T₀ has hs₀ h₀b p x).le)
    (Eventually.of_forall fun x => (hK.positive s T₁ has hs₁ h₁b q x).le) f

variable [PreconnectedSpace M]

/-- Positive overlap and separate kernel upper bounds control the distance
between actual Hn-centers of two poles, with arbitrary positive time gaps. -/
theorem IsHnCenter.dist_le_of_kernel_overlap
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T₀ T₁ U V c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hs₀ : s < T₀) (h₀b : T₀ ≤ b) (hs₁ : s < T₁) (h₁b : T₁ ≤ b)
    {p q z w : M} (hz : IsHnCenter g K p T₀ s z) (hw : IsHnCenter g K q T₁ s w)
    (hU : ∀ x, K p T₀ x s ≤ U) (hV : ∀ x, K q T₁ x s ≤ V)
    (hc : 0 < c) (hoverlap : c ≤ ∫ x, K p T₀ x s * K q T₁ x s ∂sliceVolume g s) :
    (riemannianEDistOf (g s) z w).toReal ≤
      Real.sqrt ((2 * V * (Hn (Module.finrank ℝ E) * (T₀ - s)) +
        2 * U * (Hn (Module.finrank ℝ E) * (T₁ - s))) / c) := by
  let : PseudoMetricSpace M := (g s).toPseudoMetricSpace
  have hu : Continuous (fun x => K p T₀ x s) :=
    (hK.smooth.contMDiff_spatial has hs₀ h₀b).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hv : Continuous (fun x => K q T₁ x s) :=
    (hK.smooth.contMDiff_spatial has hs₁ h₁b).continuous.comp
      (continuous_const.prodMk continuous_id)
  have hu0 : 0 ≤ᵐ[sliceVolume g s] (fun x => K p T₀ x s) :=
    Eventually.of_forall fun x => (hK.positive s T₀ has hs₀ h₀b p x).le
  have hv0 : 0 ≤ᵐ[sliceVolume g s] (fun x => K q T₁ x s) :=
    Eventually.of_forall fun x => (hK.positive s T₁ has hs₁ h₁b q x).le
  have hi : Integrable (fun x => K p T₀ x s * K q T₁ x s) (sliceVolume g s) :=
    (hu.mul hv).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hzu : Integrable (fun x => dist z x ^ 2 * K p T₀ x s) (sliceVolume g s) :=
    (((continuous_const.dist continuous_id).pow 2).mul hu).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hwv : Integrable (fun x => dist w x ^ 2 * K q T₁ x s) (sliceVolume g s) :=
    (((continuous_const.dist continuous_id).pow 2).mul hv).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hz' := hz.2
  have hw' := hw.2
  rw [conjugateKernelMeasure_of_lt g K hs₀, integral_withDensity_ofReal hu.aemeasurable hu0] at hz'
  rw [conjugateKernelMeasure_of_lt g K hs₁, integral_withDensity_ofReal hv.aemeasurable hv0] at hw'
  have hm₀ : (∫ x, dist z x ^ 2 * K p T₀ x s ∂sliceVolume g s) ≤
      Hn (Module.finrank ℝ E) * (T₀ - s) := by
    change (∫ x, (riemannianEDistOf (g s) z x).toReal ^ 2 * K p T₀ x s ∂sliceVolume g s) ≤ _
    simpa only [mul_comm] using hz'
  have hm₁ : (∫ x, dist w x ^ 2 * K q T₁ x s ∂sliceVolume g s) ≤
      Hn (Module.finrank ℝ E) * (T₁ - s) := by
    change (∫ x, (riemannianEDistOf (g s) w x).toReal ^ 2 * K q T₁ x s ∂sliceVolume g s) ≤ _
    simpa only [mul_comm] using hw'
  have hU0 := (hK.positive s T₀ has hs₀ h₀b p z).le.trans (hU z)
  have hV0 := (hK.positive s T₁ has hs₁ h₁b q w).le.trans (hV w)
  exact (dist_le_sqrt_of_density_overlap_ge z w hu0 hv0
    (Eventually.of_forall hU) (Eventually.of_forall hV) hi hzu hwv hc hoverlap).trans
    (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (add_le_add (mul_le_mul_of_nonneg_left hm₀ (by positivity))
        (mul_le_mul_of_nonneg_left hm₁ (by positivity))) hc.le))

/-- The actual Wasserstein distance is bounded by two center root moments
and the center-separation bound furnished by positive kernel overlap. -/
theorem IsHnCenter.wassersteinOne_le_of_kernel_overlap
    {g : ℝ → SmoothRiemannianMetric I M} {K : KernelFunction M} {a b s T₀ T₁ U V c : ℝ}
    (hK : IsEvolvingHeatKernel g a b K) (has : a ≤ s)
    (hs₀ : s < T₀) (h₀b : T₀ ≤ b) (hs₁ : s < T₁) (h₁b : T₁ ≤ b)
    {p q z w : M} (hz : IsHnCenter g K p T₀ s z) (hw : IsHnCenter g K q T₁ s w)
    (hU : ∀ x, K p T₀ x s ≤ U) (hV : ∀ x, K q T₁ x s ≤ V)
    (hc : 0 < c) (hoverlap : c ≤ ∫ x, K p T₀ x s * K q T₁ x s ∂sliceVolume g s) :
    (riemannianWassersteinOne (g s)
      (conjugateKernelProbability g K hK has hs₀.le h₀b p)
      (conjugateKernelProbability g K hK has hs₁.le h₁b q)).toReal ≤
      Real.sqrt (Hn (Module.finrank ℝ E) * (T₀ - s)) +
        Real.sqrt (Hn (Module.finrank ℝ E) * (T₁ - s)) +
        Real.sqrt ((2 * V * (Hn (Module.finrank ℝ E) * (T₀ - s)) +
          2 * U * (Hn (Module.finrank ℝ E) * (T₁ - s))) / c) := by
  let μ := conjugateKernelProbability g K hK has hs₀.le h₀b p
  let ν := conjugateKernelProbability g K hK has hs₁.le h₁b q
  have h₁ := riemannianWassersteinOne_toReal_triangle (g s) μ
    (Measure.dirac z).toProbabilityMeasure ν
  have h₂ := riemannianWassersteinOne_toReal_triangle (g s)
    (Measure.dirac z).toProbabilityMeasure (Measure.dirac w).toProbabilityMeasure ν
  rw [riemannianWassersteinOne_comm (g s) μ (Measure.dirac z).toProbabilityMeasure] at h₁
  rw [riemannianWassersteinOne_dirac_dirac] at h₂
  have h₃ := hz.wassersteinOne_dirac_le hK has h₀b
  have h₄ := hw.wassersteinOne_dirac_le hK has h₁b
  have h₅ := hz.dist_le_of_kernel_overlap hK has hs₀ h₀b hs₁ h₁b hw hU hV hc hoverlap
  linarith only [h₁, h₂, h₃, h₄, h₅]

end RicciFlow.Analysis.Heat.Evolving
