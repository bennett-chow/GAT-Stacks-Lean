/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Analysis.Integration.Measure.EvolvingSlabBochnerDensity
import RicciFlow.Analysis.Integration.Measure.EvolvingSlabRegularity
import RicciFlow.Analysis.Heat.Evolving.KernelRegularity
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Canonical probability on a strict-past evolving kernel slab

The measure retains the actual kernel and the actual evolving volume. Only the
closed band is controlled. Private product-density transport proves Tonelli and
Bochner Fubini separately; raw signed tests need only integrability for the
weighted measure, including where the density vanishes.

Source convention: Bamler III, arXiv:2009.03243v2, `RF-30-arxiv-2.tex`,
`Lem_transformation_estimates` (iii) and `eq_omega_k_a_def`, normalizes actual
conjugate-kernel integrals by the band length. Chow–Lu–Ni, *Hamilton's Ricci Flow*,
GSM77, `tex/chapters/chapter2.tex`, `volume form local coord formula`, motivates
positive volume density. Its oriented form imposes no orientation here. These
are convention cross-references, not verified theorem dependencies.
-/

noncomputable section
open Set MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Integration.Measure.EvolvingSlabVolume
open scoped Manifold ContDiff ENNReal
namespace RicciFlow.Analysis.Heat.Evolving
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T2Space M] [CompactSpace M]
private local instance : MeasurableSpace M := borel M
private local instance : BorelSpace M := ⟨rfl⟩

/-- Canonical kernel-weighted slab with literal normalized density. -/
def normalizedConjugateSlabMeasure
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (T : ℝ) (p : M) (s d : ℝ) : Measure (ℝ × M) :=
  (slabVolume g s d).withDensity (fun z => ENNReal.ofReal (K p T z.2 z.1 / (d - s)))

private theorem reference_mem (q : SmoothRiemannianMetric I M) (s d : ℝ) :
    ∀ᵐ z ∂referenceProduct q s d, z ∈ slab (M := M) s d := by
  let : SigmaFinite (riemannianVolumeMeasure (I := I) (M := M) q) :=
    riemannianVolumeMeasure_sigmaFinite q
  rw [referenceProduct, slabTime, Measure.restrict_prod_eq_prod_univ]
  exact ae_restrict_mem (measurableSet_Icc.prod MeasurableSet.univ)

private theorem band_aestrong (q : SmoothRiemannianMetric I M) (s d : ℝ)
    (f : ℝ × M → ℝ) (hf : ContinuousOn f (slab (M := M) s d)) :
    AEStronglyMeasurable f (referenceProduct q s d) := by
  classical
  have hm : Measurable ((slab (M := M) s d).indicator f) :=
    hf.measurable_piecewise continuousOn_const
      (measurableSet_Icc.prod MeasurableSet.univ)
  apply hm.aestronglyMeasurable.congr
  filter_upwards [reference_mem q s d] with z hz
  exact indicator_of_mem hz _

private theorem kernel_band_continuous
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a B s d T : ℝ) (p : M) (hK : IsEvolvingHeatKernel g a B K)
    (has : a ≤ s) (hdT : d < T) (hTB : T ≤ B) :
    ContinuousOn (fun z : ℝ × M => K p T z.2 z.1 / (d - s))
      (slab (M := M) s d) := by
  exact ((hK.smooth.contMDiff_earlier hTB p).continuousOn.mono
    (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans_lt hdT⟩, hz.2⟩)).div_const _

private theorem kernel_flatten
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a B s d T : ℝ) (p : M) (hK : IsEvolvingHeatKernel g a B K)
    (hg : BandChartGram g s d) (has : a ≤ s) (hdT : d < T) (hTB : T ≤ B)
    (q : SmoothRiemannianMetric I M) :
    normalizedConjugateSlabMeasure g K T p s d =
      (referenceProduct q s d).withDensity (fun z =>
        ENNReal.ofReal (volumeRatio q g z) * ENNReal.ofReal (K p T z.2 z.1 / (d - s))) := by
  have hk := (band_aestrong q s d _
    (kernel_band_continuous g K a B s d T p hK has hdT hTB)).aemeasurable.ennreal_ofReal
  rw [normalizedConjugateSlabMeasure,
    ← (slabVolume_reference_independence g s d hg q (g s)).2]
  exact (withDensity_mul₀ (bandDensity g s d hg q).2.2.2.2 hk).symm

private theorem kernel_slice_density
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a B s d T : ℝ) (p : M) (hK : IsEvolvingHeatKernel g a B K)
    (has : a ≤ s) (hsd : s < d) (hdT : d < T) (hTB : T ≤ B)
    (q : SmoothRiemannianMetric I M) (t : ℝ) (ht : t ∈ Icc s d) :
    (riemannianVolumeMeasure (I := I) (M := M) q).withDensity
      (fun x => ENNReal.ofReal (volumeRatio q g (t, x)) *
        ENNReal.ofReal (K p T x t / (d - s))) =
      (ENNReal.ofReal (d - s))⁻¹ • conjugateKernelMeasure g K T p t := by
  have hlt : t < T := ht.2.trans_lt hdT
  have hk : Measurable (fun x => ENNReal.ofReal (K p T x t)) :=
    ((hK.smooth.contMDiff_spatial (has.trans ht.1) hlt hTB).continuous.comp
      (continuous_const.prodMk continuous_id)).measurable.ennreal_ofReal
  have hr : Measurable (fun x => ENNReal.ofReal (volumeRatio q g (t, x))) :=
    (riemannianVolumeDensity_contMDiff q (g t)).continuous.measurable.ennreal_ofReal
  rw [conjugateKernelMeasure_of_lt g K hlt, sliceVolume,
    riemannianVolumeMeasure_eq_withDensity q (g t)]
  change _ = (ENNReal.ofReal (d - s))⁻¹ •
    (((riemannianVolumeMeasure (I := I) (M := M) q).withDensity
      (fun x => ENNReal.ofReal (volumeRatio q g (t, x)))).withDensity
      (fun x => ENNReal.ofReal (K p T x t)))
  rw [← withDensity_mul₀ hr.aemeasurable hk.aemeasurable,
    ← withDensity_smul' _ _ (ENNReal.inv_ne_top.mpr (ne_of_gt
      (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsd))))]
  congr 1
  funext x
  simp only [Pi.smul_apply, Pi.mul_apply, smul_eq_mul]
  rw [ENNReal.ofReal_div_of_pos (sub_pos.mpr hsd), div_eq_mul_inv]
  ac_rfl

private theorem kernel_integrals
    (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a B s d T : ℝ) (p : M) (hK : IsEvolvingHeatKernel g a B K)
    (hg : BandChartGram g s d) (has : a ≤ s) (hsd : s < d)
    (hdT : d < T) (hTB : T ≤ B) :
    (∀ F : ℝ × M → ℝ≥0∞, Measurable F →
      AEMeasurable (fun t => ∫⁻ x, F (t, x) ∂conjugateKernelMeasure g K T p t)
        (slabTime s d) ∧
      (∫⁻ z, F z ∂normalizedConjugateSlabMeasure g K T p s d) =
        (ENNReal.ofReal (d - s))⁻¹ *
          ∫⁻ t, ∫⁻ x, F (t, x) ∂conjugateKernelMeasure g K T p t ∂slabTime s d) ∧
    (∀ F : ℝ × M → ℝ, Integrable F (normalizedConjugateSlabMeasure g K T p s d) →
      (∀ᵐ t ∂slabTime s d, Integrable (fun x => F (t, x))
        (conjugateKernelMeasure g K T p t)) ∧
      Integrable (fun t => ∫ x, |F (t, x)| ∂conjugateKernelMeasure g K T p t)
        (slabTime s d) ∧
      (∫ z, F z ∂normalizedConjugateSlabMeasure g K T p s d) =
        (d - s)⁻¹ * ∫ t, ∫ x, F (t, x) ∂conjugateKernelMeasure g K T p t ∂slabTime s d) := by
  let q := g s
  let m := riemannianVolumeMeasure (I := I) (M := M) q
  let ρ : ℝ × M → ℝ≥0∞ := fun z => ENNReal.ofReal (volumeRatio q g z) *
    ENNReal.ofReal (K p T z.2 z.1 / (d - s))
  let c := (ENNReal.ofReal (d - s))⁻¹
  let : SigmaFinite m := riemannianVolumeMeasure_sigmaFinite q
  let : IsFiniteMeasure (slabTime s d) := by unfold slabTime; infer_instance
  have hc0 : c ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top
  have hcfin : c ≠ ⊤ := ENNReal.inv_ne_top.mpr (ne_of_gt
    (ENNReal.ofReal_pos.mpr (sub_pos.mpr hsd)))
  have hcr : c.toReal = (d - s)⁻¹ := by
    simp only [c, ENNReal.toReal_inv, ENNReal.toReal_ofReal (sub_nonneg.mpr hsd.le)]
  have hcr0 : c.toReal ≠ 0 := ENNReal.toReal_ne_zero.mpr ⟨hc0, hcfin⟩
  have hρ : AEMeasurable ρ ((slabTime s d).prod m) :=
    (bandDensity g s d hg q).2.2.2.2.mul
      (band_aestrong q s d _
        (kernel_band_continuous g K a B s d T p hK has hdT hTB)).aemeasurable.ennreal_ofReal
  have hρfin : ∀ᵐ z ∂(slabTime s d).prod m, ρ z < ⊤ :=
    Filter.Eventually.of_forall (fun _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hρs (t : ℝ) (ht : t ∈ Icc s d) : Measurable (fun x => ρ (t, x)) := by
    have hr : Measurable (fun x => ENNReal.ofReal (volumeRatio q g (t, x))) :=
      (riemannianVolumeDensity_contMDiff q (g t)).continuous.measurable.ennreal_ofReal
    have hk : Continuous (fun x => K p T x t) :=
      (hK.smooth.contMDiff_spatial (has.trans ht.1) (ht.2.trans_lt hdT) hTB).continuous.comp
        (continuous_const.prodMk continuous_id)
    exact hr.mul (hk.div_const (d - s)).measurable.ennreal_ofReal
  have hslice (t : ℝ) (ht : t ∈ Icc s d) :
      m.withDensity (fun x => ρ (t, x)) = c • conjugateKernelMeasure g K T p t :=
    kernel_slice_density g K a B s d T p hK has hsd hdT hTB q t ht
  have htime : ∀ᵐ t ∂slabTime s d, t ∈ Icc s d := ae_restrict_mem measurableSet_Icc
  have hflat := kernel_flatten g K a B s d T p hK hg has hdT hTB q
  have hsi (t : ℝ) (ht : t ∈ Icc s d) (F : M → ℝ) :
      (∫ x, (ρ (t, x)).toReal * F x ∂m) =
        c.toReal * ∫ x, F x ∂conjugateKernelMeasure g K T p t := by
    calc
      _ = ∫ x, F x ∂m.withDensity (fun x => ρ (t, x)) := by
        simpa only [smul_eq_mul] using (integral_withDensity_eq_integral_toReal_smul₀
          (hρs t ht).aemeasurable
          (Filter.Eventually.of_forall (fun _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) F).symm
      _ = _ := by rw [hslice t ht, integral_smul_measure, smul_eq_mul]
  refine ⟨?_, ?_⟩
  · intro F hF
    have hw : AEMeasurable (fun z => ρ z * F z) ((slabTime s d).prod m) := hρ.mul hF.aemeasurable
    have hs (t : ℝ) (ht : t ∈ Icc s d) :
        (∫⁻ x, ρ (t, x) * F (t, x) ∂m) =
          c * ∫⁻ x, F (t, x) ∂conjugateKernelMeasure g K T p t := by
      calc
        _ = ∫⁻ x, F (t, x) ∂m.withDensity (fun x => ρ (t, x)) := by
          exact (lintegral_withDensity_eq_lintegral_mul₀ (hρs t ht).aemeasurable
            ((hF.comp (measurable_const.prodMk measurable_id)).aemeasurable :
              AEMeasurable (fun x => F (t, x)) m)).symm
        _ = _ := by rw [hslice t ht, lintegral_smul_measure, smul_eq_mul]
    have hscaled : AEMeasurable
        (fun t => c * ∫⁻ x, F (t, x) ∂conjugateKernelMeasure g K T p t) (slabTime s d) :=
      hw.lintegral_prod_right'.congr (htime.mono (fun t ht => hs t ht))
    have hraw : AEMeasurable
        (fun t => ∫⁻ x, F (t, x) ∂conjugateKernelMeasure g K T p t) (slabTime s d) := by
      simpa only [← mul_assoc, ENNReal.inv_mul_cancel hc0 hcfin, one_mul] using
        hscaled.const_mul c⁻¹
    refine ⟨hraw, ?_⟩
    rw [hflat]
    change (∫⁻ z, F z ∂((slabTime s d).prod m).withDensity ρ) = _
    rw [lintegral_withDensity_eq_lintegral_mul₀ hρ hF.aemeasurable]
    change (∫⁻ z, ρ z * F z ∂(slabTime s d).prod m) = _
    rw [lintegral_prod _ hw]
    calc
      _ = ∫⁻ t, c * ∫⁻ x, F (t, x) ∂conjugateKernelMeasure g K T p t ∂slabTime s d :=
        lintegral_congr_ae (htime.mono (fun t ht => hs t ht))
      _ = _ := lintegral_const_mul'' c hraw
  · intro F hF
    rw [hflat] at hF ⊢
    change Integrable F (((slabTime s d).prod m).withDensity ρ) at hF
    have hw : Integrable (fun z => (ρ z).toReal * F z) ((slabTime s d).prod m) := by
      simpa only [smul_eq_mul] using (integrable_withDensity_iff_integrable_smul₀' hρ hρfin).mp hF
    have hnorm (t : ℝ) (ht : t ∈ Icc s d) :
        (∫ x, ‖(ρ (t, x)).toReal * F (t, x)‖ ∂m) =
          c.toReal * ∫ x, |F (t, x)| ∂conjugateKernelMeasure g K T p t := by
      simpa only [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg] using
        hsi t ht (fun x => |F (t, x)|)
    refine ⟨?_, ?_, ?_⟩
    · filter_upwards [htime, hw.prod_right_ae] with t ht hwt
      apply (integrable_smul_measure hc0 hcfin).mp
      rw [← hslice t ht]
      apply (integrable_withDensity_iff_integrable_smul₀' (hρs t ht).aemeasurable
        (Filter.Eventually.of_forall (fun _ =>
      ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top))).mpr
      simpa only [smul_eq_mul] using hwt
    · have hi := hw.integral_norm_prod_left.const_mul c.toReal⁻¹
      apply hi.congr
      filter_upwards [htime] with t ht
      rw [hnorm t ht, ← mul_assoc, inv_mul_cancel₀ hcr0, one_mul]
    · change (∫ z, F z ∂((slabTime s d).prod m).withDensity ρ) = _
      rw [integral_withDensity_eq_integral_toReal_smul₀ hρ hρfin]
      simp only [smul_eq_mul]
      rw [integral_prod _ hw]
      calc
        _ = ∫ t, c.toReal * ∫ x, F (t, x) ∂conjugateKernelMeasure g K T p t ∂slabTime s d :=
          integral_congr_ae (htime.mono (fun t ht => hsi t ht (fun x => F (t, x))))
        _ = _ := by rw [integral_const_mul, hcr]

/-- The canonical normalized strict-past slab is a probability measure, with
actual-kernel nonnegative and integrable signed disintegration identities. -/
theorem conjugateSlab_probability_integrals :
  ∀ (g : ℝ → SmoothRiemannianMetric I M) (K : KernelFunction M)
    (a B s d T : ℝ) (p : M),
    IsEvolvingHeatKernel g a B K → MetricFamilyLocallySmoothOn g a B →
    a ≤ s → s < d → d < T → T ≤ B →
    let V := slabVolume g s d
    let μ := normalizedConjugateSlabMeasure g K T p s d
    let ν := fun t => conjugateKernelMeasure g K T p t
    0 < d - s ∧ ENNReal.ofReal (d - s) ≠ 0 ∧
    ENNReal.ofReal (d - s) ≠ ⊤ ∧
    μ (univ : Set (ℝ × M)) = 1 ∧ IsProbabilityMeasure μ ∧
    μ (slab (M := M) s d)ᶜ = 0 ∧
    AEStronglyMeasurable (fun z : ℝ × M => K p T z.2 z.1 / (d - s)) V ∧
    (∀ q : SmoothRiemannianMetric I M,
      μ = (referenceProduct q s d).withDensity (fun z =>
        ENNReal.ofReal (volumeRatio q g z) *
          ENNReal.ofReal (K p T z.2 z.1 / (d - s)))) ∧
    (∀ F : ℝ × M → ℝ≥0∞, Measurable F →
      AEMeasurable (fun t => ∫⁻ x, F (t, x) ∂ν t) (slabTime s d) ∧
      (∫⁻ z, F z ∂μ) = (ENNReal.ofReal (d - s))⁻¹ *
        ∫⁻ t, ∫⁻ x, F (t, x) ∂ν t ∂slabTime s d) ∧
    (∀ F : ℝ × M → ℝ, Integrable F μ →
      (∀ᵐ t ∂slabTime s d, Integrable (fun x => F (t, x)) (ν t)) ∧
      Integrable (fun t => ∫ x, |F (t, x)| ∂ν t) (slabTime s d) ∧
      (∫ z, F z ∂μ) = (d - s)⁻¹ *
        ∫ t, ∫ x, F (t, x) ∂ν t ∂slabTime s d) ∧
    (∀ F : ℝ × M → ℝ, ContinuousOn F (slab (M := M) s d) →
      AEStronglyMeasurable F μ ∧ Integrable F μ) := by
  intro g K a B s d T p hK hg has hsd hdT hTB
  dsimp only
  have hL : 0 < d - s := sub_pos.mpr hsd
  have hL0 : ENNReal.ofReal (d - s) ≠ 0 := ne_of_gt (ENNReal.ofReal_pos.mpr hL)
  have hgband : BandChartGram g s d := by
    intro α i j
    exact ((DifferentialGeometry.Geometry.Curvature.chartGramMatrix_joint_contMDiffOn
      g (Icc a B) hg.contMDiffOn α i j).continuousOn).mono
      (fun z hz => ⟨⟨has.trans hz.1.1, hz.1.2.trans (hdT.le.trans hTB)⟩, hz.2⟩)
  have hint := kernel_integrals g K a B s d T p hK hgband has hsd hdT hTB
  have hsupport : (normalizedConjugateSlabMeasure g K T p s d)
      (slab (M := M) s d)ᶜ = 0 :=
    (withDensity_absolutelyContinuous _ _)
      (slabVolume_support_and_degeneracy g s d).1
  have hmass : (normalizedConjugateSlabMeasure g K T p s d) univ = 1 := by
    have hi := (hint.1 (fun _ => 1) measurable_const).2
    simp only [lintegral_one] at hi
    rw [hi]
    have hν : (fun t => (conjugateKernelMeasure g K T p t) univ) =ᵐ[slabTime s d]
        (fun _ => (1 : ℝ≥0∞)) := by
      filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc] with t ht
      let := hK.isProbabilityMeasure_conjugate (has.trans ht.1) (ht.2.trans hdT.le) hTB p
      exact measure_univ
    rw [lintegral_congr_ae hν, lintegral_one]
    have htime : slabTime s d univ = ENNReal.ofReal (d - s) := by
      simp [slabTime, Real.volume_Icc]
    rw [htime, ENNReal.inv_mul_cancel hL0 ENNReal.ofReal_ne_top]
  let hprob : IsProbabilityMeasure (normalizedConjugateSlabMeasure g K T p s d) := ⟨hmass⟩
  have hraw : AEStronglyMeasurable
      (fun z : ℝ × M => K p T z.2 z.1 / (d - s)) (slabVolume g s d) :=
    (slabVolume_bochner_density g s d hgband (g s) _).1.mpr
      (band_aestrong (g s) s d _ (kernel_band_continuous g K a B s d T p hK has hdT hTB))
  refine ⟨hL, hL0, ENNReal.ofReal_ne_top, hmass, hprob, hsupport, hraw,
    kernel_flatten g K a B s d T p hK hgband has hdT hTB, hint.1, hint.2, ?_⟩
  intro F hF
  have hm : AEStronglyMeasurable F (normalizedConjugateSlabMeasure g K T p s d) := by
    rw [kernel_flatten g K a B s d T p hK hgband has hdT hTB (g s)]
    exact (band_aestrong (g s) s d F hF).mono_ac (withDensity_absolutelyContinuous _ _)
  refine ⟨hm, ?_⟩
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_univ : IsCompact (univ : Set M))).exists_bound_of_continuousOn hF
  apply (integrable_const C).mono' hm
  have hmem : ∀ᵐ z ∂normalizedConjugateSlabMeasure g K T p s d,
      z ∈ slab (M := M) s d := by
    rw [ae_iff]
    exact hsupport
  filter_upwards [hmem] with z hz
  exact hC z hz

end RicciFlow.Analysis.Heat.Evolving
