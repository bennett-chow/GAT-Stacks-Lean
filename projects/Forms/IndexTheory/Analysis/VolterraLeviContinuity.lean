import IndexTheory.Analysis.VolterraParametrix

/-!
# Joint continuity of the Levi correction

`E_t(x, y) = Q_t(x, y) + ∫₀ᵗ ∫ Q_{t−s}(x, z) S_s(z, y) dμ(z) ds` is continuous on `(0, T) × X × X`.
-/

noncomputable section

open Set Filter Topology MeasureTheory intervalIntegral

namespace IndexTheory

namespace Volterra

section LeviContinuity

variable {X : Type*} [TopologicalSpace X] [CompactSpace X] [TopologicalSpace.MetrizableSpace X]
  [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X] (μ : Measure X) [IsFiniteMeasure μ]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

theorem integrableOn_rpow_Ioo {β T : ℝ} (hβ : β < 1) (hT : 0 < T) :
    IntegrableOn (fun r : ℝ => r ^ (-β)) (Ioo 0 T) :=
  ((intervalIntegrable_iff_integrableOn_Ioc_of_le hT.le).mp
    (intervalIntegrable_rpow' (by linarith))).mono_set Ioo_subset_Ioc_self

variable {Q R : ℝ → X → X → (V →L[ℝ] V)} {T A a β : ℝ} (H : ParametrixHyp μ Q R T A a β)
include H

omit [SecondCountableTopology X] in
/-- The Volterra part of the Levi correction, rewritten with the parametrix time as variable. -/
theorem ParametrixHyp.levi_conv_eq {t : ℝ} (x y : X) :
    ∫ s in (0 : ℝ)..t, (∫ z, (Q (t - s) x z).comp (kernelSeries μ R H.hRc s (z, y)) ∂μ) =
      ∫ r in (0 : ℝ)..t, (∫ z, (Q r x z).comp (kernelSeries μ R H.hRc (t - r) (z, y)) ∂μ) := by
  have h := intervalIntegral.integral_comp_sub_left
    (fun s => ∫ z, (Q (t - s) x z).comp (kernelSeries μ R H.hRc s (z, y)) ∂μ) (a := 0) (b := t) t
  simp only [sub_sub_cancel, sub_self, sub_zero] at h
  exact h.symm

/-- **Joint continuity of the Levi correction** on `(0, T) × X × X`. -/
theorem ParametrixHyp.continuousOn_levi :
    ContinuousOn (fun q : ℝ × X × X => levi μ Q R H.hRc q.1 q.2.1 q.2.2) (Ioo 0 T ×ˢ univ) := by
  obtain ⟨CS, hCS0, hCS⟩ := H.exists_series_bound μ
  have hβ1 := H.hβ1
  have hT := H.hT
  have hSc : ContinuousOn (fun q : ℝ × X × X => kernelSeries μ R H.hRc q.1 (q.2.1, q.2.2))
      (Icc 0 T ×ˢ univ) := continuousOn_kernelSeries_apply μ (hR := H.hRc) H.hT H.hA H.ha H.hR
  -- the integrand in the new time variable
  set hfun : ℝ × X × X → ℝ → (V →L[ℝ] V) := fun p r =>
    ∫ z, (Q r p.2.1 z).comp (kernelSeries μ R H.hRc (p.1 - r) (z, p.2.2)) ∂μ with hfundef
  have hcont_r : ∀ r ∈ Ioo (0 : ℝ) T,
      ContinuousOn (fun p : ℝ × X × X => hfun p r) (Ioo r T ×ˢ univ) := by
    intro r hr
    refine continuousOn_integral_of_continuousOn μ (isOpen_Ioo.prod isOpen_univ) ?_
    have h1 : ContinuousOn (fun q : (ℝ × X × X) × X => Q r q.1.2.1 q.2)
        ((Ioo r T ×ˢ univ) ×ˢ univ) :=
      (H.hQc.comp_continuous (f := fun q : (ℝ × X × X) × X => ((r, q.1.2.1, q.2) : ℝ × X × X))
        (continuous_const.prodMk ((continuous_fst.comp (continuous_snd.comp continuous_fst)).prodMk
          continuous_snd)) (fun _ => ⟨hr.1, mem_univ _⟩)).continuousOn
    have h2 : ContinuousOn (fun q : (ℝ × X × X) × X =>
        kernelSeries μ R H.hRc (q.1.1 - r) (q.2, q.1.2.2)) ((Ioo r T ×ˢ univ) ×ˢ univ) := by
      refine hSc.comp (((continuous_fst.comp continuous_fst).sub continuous_const).prodMk
        (continuous_snd.prodMk (continuous_snd.comp (continuous_snd.comp continuous_fst)))).continuousOn ?_
      intro q hq
      have hq1 : q.1.1 ∈ Ioo r T := hq.1.1
      refine ⟨?_, mem_univ _⟩
      show q.1.1 - r ∈ Icc 0 T
      constructor <;> linarith [hq1.1, hq1.2, hr.1]
    exact h1.clm_comp h2
  have hbound : ∀ p : ℝ × X × X, p.1 ∈ Ioo (0 : ℝ) T → ∀ r ∈ Ioo (0 : ℝ) T, r < p.1 →
      ‖hfun p r‖ ≤ CS * A * r ^ (-β) := by
    intro p hp r hr hrp
    have hint : Integrable (fun z => ‖Q r p.2.1 z‖) μ := by
      refine integrable_of_continuous μ (Continuous.norm ?_)
      exact H.hQc.comp_continuous (f := fun z : X => ((r, p.2.1, z) : ℝ × X × X))
        (continuous_const.prodMk (continuous_const.prodMk continuous_id))
        (fun _ => ⟨hr.1, mem_univ _⟩)
    have hS : ‖kernelSeries μ R H.hRc (p.1 - r)‖ ≤ CS :=
      hCS _ ⟨by linarith, by linarith [hp.2, hr.1]⟩
    calc ‖hfun p r‖ ≤ ∫ z, ‖Q r p.2.1 z‖ * CS ∂μ :=
          norm_integral_le_of_norm_le (hint.mul_const _) (Eventually.of_forall fun z =>
            (ContinuousLinearMap.opNorm_comp_le _ _).trans (mul_le_mul_of_nonneg_left
              ((BoundedContinuousFunction.norm_coe_le_norm _ _).trans hS) (norm_nonneg _)))
      _ = (∫ z, ‖Q r p.2.1 z‖ ∂μ) * CS := MeasureTheory.integral_mul_const _ _
      _ ≤ (A * r ^ (-β)) * CS :=
          mul_le_mul_of_nonneg_right (H.hrow r ⟨hr.1, hr.2.le⟩ p.2.1) hCS0
      _ = CS * A * r ^ (-β) := by ring
  -- the Volterra part as an integral over `(0, T)` with an indicator
  have hrep : ∀ p : ℝ × X × X, p.1 ∈ Ioo (0 : ℝ) T →
      ∫ s in (0 : ℝ)..p.1, (∫ z, (Q (p.1 - s) p.2.1 z).comp
          (kernelSeries μ R H.hRc s (z, p.2.2)) ∂μ) =
        ∫ r in Ioo 0 T, (Iio p.1).indicator (fun r => hfun p r) r := by
    intro p hp
    have hset : Ioo 0 T ∩ Iio p.1 = Ioo 0 p.1 := by
      ext r
      simp only [mem_Ioo, mem_inter_iff, mem_Iio]
      constructor
      · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2.trans hp.2⟩, h2⟩
    rw [H.levi_conv_eq μ p.2.1 p.2.2, integral_of_le hp.1.le, integral_Ioc_eq_integral_Ioo,
      setIntegral_indicator measurableSet_Iio, hset]
  have hconv : ContinuousOn (fun p : ℝ × X × X => ∫ r in Ioo 0 T,
      (Iio p.1).indicator (fun r => hfun p r) r) (Ioo 0 T ×ˢ univ) := by
    intro p₀ hp₀
    refine (continuousAt_of_dominated (bound := fun r => CS * A * r ^ (-β)) ?_ ?_
      ((integrableOn_rpow_Ioo hβ1 hT).const_mul (CS * A)) ?_).continuousWithinAt
    · filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp₀] with p hp
      refine (aestronglyMeasurable_indicator_iff measurableSet_Iio).mpr ?_
      rw [Measure.restrict_restrict measurableSet_Iio]
      refine ContinuousOn.aestronglyMeasurable ?_ (measurableSet_Iio.inter measurableSet_Ioo)
      intro r hr
      have hr' : r ∈ Ioo (0 : ℝ) T := ⟨hr.2.1, hr.2.2⟩
      have hpr : p ∈ Ioo r T ×ˢ (univ : Set (X × X)) := ⟨⟨hr.1, hp.1.2⟩, mem_univ _⟩
      -- continuity in `r` at fixed `p`
      have hc : ContinuousOn (fun r' => hfun p r') (Ioo 0 p.1) := by
        refine continuousOn_integral_of_continuousOn μ isOpen_Ioo ?_
        have h1 : ContinuousOn (fun q : ℝ × X => Q q.1 p.2.1 q.2) (Ioo 0 p.1 ×ˢ univ) :=
          H.hQc.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
            (fun q hq => ⟨hq.1.1, mem_univ _⟩)
        have h2 : ContinuousOn (fun q : ℝ × X => kernelSeries μ R H.hRc (p.1 - q.1) (q.2, p.2.2))
            (Ioo 0 p.1 ×ˢ univ) :=
          hSc.comp ((continuous_const.sub continuous_fst).prodMk
            (continuous_snd.prodMk continuous_const)).continuousOn
            (fun q hq => by
              have hq1 : q.1 ∈ Ioo 0 p.1 := hq.1
              refine ⟨?_, mem_univ _⟩
              show p.1 - q.1 ∈ Icc 0 T
              constructor <;> linarith [hq1.1, hq1.2, hp.1.2])
        exact h1.clm_comp h2
      exact (hc r ⟨hr.2.1, hr.1⟩).mono_of_mem_nhdsWithin
        (mem_nhdsWithin_of_mem_nhds (Ioo_mem_nhds hr.2.1 hr.1))
    · filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hp₀] with p hp
      refine (ae_restrict_iff' measurableSet_Ioo).mpr (Eventually.of_forall fun r hr => ?_)
      by_cases hrp : r < p.1
      · rw [indicator_of_mem (show r ∈ Iio p.1 from hrp)]
        exact hbound p hp.1 r hr hrp
      · rw [indicator_of_notMem (show r ∉ Iio p.1 from hrp), norm_zero]
        exact mul_nonneg (mul_nonneg hCS0 H.hA) (Real.rpow_nonneg hr.1.le _)
    · filter_upwards [ae_restrict_mem measurableSet_Ioo,
        ae_restrict_of_ae (show ∀ᵐ r ∂(volume : Measure ℝ), r ≠ p₀.1 by rw [ae_iff]; simp)]
        with r hr hrt
      rcases lt_or_gt_of_ne hrt with hlt | hgt
      · have hpr : p₀ ∈ Ioo r T ×ˢ (univ : Set (X × X)) := ⟨⟨hlt, hp₀.1.2⟩, mem_univ _⟩
        refine ((hcont_r r hr).continuousAt
          ((isOpen_Ioo.prod isOpen_univ).mem_nhds hpr)).congr ?_
        filter_upwards [(isOpen_Ioo.prod isOpen_univ).mem_nhds hpr] with p hp
        rw [indicator_of_mem (show r ∈ Iio p.1 from hp.1.1)]
      · refine continuousAt_const.congr (f := fun _ => (0 : V →L[ℝ] V)) ?_
        filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds (Iio_mem_nhds hgt)] with p hp
        rw [indicator_of_notMem (show r ∉ Iio p.1 from fun h => absurd (mem_Iio.mp h)
          (not_lt.mpr (mem_Iio.mp hp).le))]
  have hQ : ContinuousOn (fun q : ℝ × X × X => Q q.1 q.2.1 q.2.2) (Ioo 0 T ×ˢ univ) :=
    H.hQc.mono (prod_mono Ioo_subset_Ioi_self le_rfl)
  refine (hQ.add hconv).congr (fun q hq => ?_)
  simp only [levi]
  rw [hrep q hq.1]
  rfl


end LeviContinuity

end Volterra

end IndexTheory
