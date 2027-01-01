/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.MeasureTheory.TranslatedBilinearRepresentatives

/-! # Moving mass quotient on a translated diagonal test -/
noncomputable section
open Set Filter
open scoped Topology ENNReal InnerProductSpace
namespace MeasureTheory

private lemma compact_weight_bound {η : ℝ → ℝ} (hc : Continuous η)
    (hs : HasCompactSupport η) : ∃ B : ℝ, 0 ≤ B ∧ ∀ t, ‖η t‖ ≤ B := by
  obtain ⟨B, hB⟩ := hs.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun t => ?_⟩
  by_cases ht : t ∈ tsupport η
  · exact (hB t ht).trans (le_max_right _ _)
  · simp only [image_eq_zero_of_notMem_tsupport ht, norm_zero]
    exact le_max_left _ _

private lemma support_shift_mem {η : ℝ → ℝ} (hs : HasCompactSupport η)
    {lo hi : ℝ} (hsub : tsupport η ⊆ Ioo lo hi) :
    ∀ᶠ h : ℝ in 𝓝 0, ∀ t ∈ tsupport η, t + h ∈ Icc lo hi := by
  apply hs.eventually_forall_of_forall_eventually
  intro t ht
  have hp := hsub ht
  have hh : ∀ᶠ p : ℝ × ℝ in 𝓝 ((0 : ℝ), t), p.2 + p.1 ∈ Ioo lo hi :=
    (continuous_snd.add continuous_fst).continuousAt.eventually
      (by simpa only [Pi.add_apply, add_zero] using isOpen_Ioo.eventually_mem hp)
  exact hh.mono (fun _ h => ⟨h.1.le, h.2.le⟩)

private def shift {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞}
    (h : ℝ) (u : Lp X p (volume : Measure ℝ)) : Lp X p (volume : Measure ℝ) :=
  Lp.compMeasurePreserving (fun t => t + h) (measurePreserving_add_right volume h) u

private lemma continuous_shift {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞}
    [Fact (1 ≤ p)] (hp : p ≠ ∞) :
    Continuous (fun z : ℝ × Lp X p (volume : Measure ℝ) => shift z.1 z.2) := by
  let g : C(ℝ, C(ℝ, ℝ)) := (ContinuousMap.mk (fun p : ℝ × ℝ => p.2 + p.1)
    (continuous_snd.add continuous_fst)).curry
  exact continuous_snd.compMeasurePreservingLp (g.continuous.comp continuous_fst)
    (fun z => measurePreserving_add_right volume z.1) hp

private lemma shift_ae {X : Type*} [NormedAddCommGroup X] {p : ℝ≥0∞}
    (h : ℝ) (u : Lp X p (volume : Measure ℝ)) :
    shift h u =ᵐ[volume] fun t => u (t + h) :=
  Lp.coeFn_compMeasurePreserving u (measurePreserving_add_right volume h)

private lemma norm_product_integral_le {Ω X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedAddCommGroup Y] (u : Lp X 2 μ) (v : Lp Y 2 μ) :
    (∫ t, ‖u t‖ * ‖v t‖ ∂μ) ≤ ‖u‖ * ‖v‖ := by
  let a := (Lp.memLp u).norm.toLp (fun t => ‖u t‖)
  let b := (Lp.memLp v).norm.toLp (fun t => ‖v t‖)
  have ha : a =ᵐ[μ] fun t => ‖u t‖ := MemLp.coeFn_toLp _
  have hb : b =ᵐ[μ] fun t => ‖v t‖ := MemLp.coeFn_toLp _
  have han : ‖a‖ = ‖u‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable u), Lp.norm_def]
  have hbn : ‖b‖ = ‖v‖ := by
    rw [Lp.norm_toLp, eLpNorm_norm _ (Lp.aestronglyMeasurable v), Lp.norm_def]
  have he : (∫ t, ‖u t‖ * ‖v t‖ ∂μ) = ⟪a, b⟫_ℝ := by
    rw [L2.inner_def]
    apply integral_congr_ae
    filter_upwards [ha, hb] with t hat hbt
    simp only [Real.inner_apply, hat, hbt]
  rw [he, ← han, ← hbn]
  exact real_inner_le_norm _ _

private lemma borel_pair_aesm {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (B : ℝ × (X × Y) → ℝ)
    (hB : @Measurable _ _ (borel _) (borel _) B)
    {a : ℝ → ℝ} (ha : Continuous a)
    (u : Lp X 2 (volume : Measure ℝ)) (v : Lp Y 2 (volume : Measure ℝ)) :
    AEStronglyMeasurable (fun t => B (a t, (u t, v t))) volume := by
  let : MeasurableSpace (ℝ × (X × Y)) := borel _
  let : BorelSpace (ℝ × (X × Y)) := ⟨rfl⟩
  exact (hB.comp_aemeasurable
    (ha.aestronglyMeasurable.prodMk
      ((Lp.aestronglyMeasurable u).prodMk (Lp.aestronglyMeasurable v))).aemeasurable)
    |>.aestronglyMeasurable

theorem localized_translated_diagonal_quotient
    {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (J R : ℝ → X →L[ℝ] X →L[ℝ] ℝ)
    (hJm : @Measurable _ _ (borel _) (borel _)
      (fun p : ℝ × (X × X) => J p.1 p.2.1 p.2.2))
    (hRm : @Measurable _ _ (borel _) (borel _)
      (fun p : ℝ × (X × X) => R p.1 p.2.1 p.2.2))
    {C L lo hi : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hRb : ∀ t x y, |R t x y| ≤ C * ‖x‖ * ‖y‖)
    (hJb : ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, ∀ x y,
      |(J t - J s) x y| ≤ L * |t - s| * ‖x‖ * ‖y‖)
    (hFTC : ∀ a ∈ Icc lo hi, ∀ b ∈ Icc lo hi, ∀ x y,
      J b x y - J a x y = ∫ r in a..b, R r x y)
    (η : ℝ → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo lo hi)
    (u : ℝ → X) (hu : MemLp u 2 volume) :
    (∀ᶠ h : ℝ in 𝓝[≠] 0,
      Integrable (fun t => η t * ((J (t + h) - J t) (u (t + h)) (u (t + h)) / h)) volume) ∧
    Tendsto (fun h : ℝ => ∫ t,
      ‖η t * ((J (t + h) - J t) (u (t + h)) (u (t + h)) / h - R t (u t) (u t))‖)
      (𝓝[≠] 0) (𝓝 0) := by
  let U := hu.toLp u
  have hUa : U =ᵐ[volume] u := MemLp.coeFn_toLp _
  let V : ℝ → Lp X 2 (volume : Measure ℝ) := fun h => shift h U
  let d : ℝ → Lp X 2 (volume : Measure ℝ) := fun h => V h - U
  have hVa (h : ℝ) : V h =ᵐ[volume] fun t => u (t + h) :=
    (shift_ae h U).trans
      ((measurePreserving_add_right volume h).quasiMeasurePreserving.ae_eq_comp hUa)
  have hda (h : ℝ) : d h =ᵐ[volume] fun t => u (t + h) - u t := by
    filter_upwards [Lp.coeFn_sub (V h) U, hVa h, hUa] with t hd hv hu'
    simpa only [d, Pi.sub_apply, hv, hu'] using hd
  obtain ⟨hbaseI, hbaseL⟩ := localized_translated_bilinear_quotient_memLp J R hJm hRm
    hC hL hRb hJb hFTC η hη hηc hηs u u hu hu
  obtain ⟨B, hB0, hB⟩ := compact_weight_bound hη hηc
  let G : ℝ → ℝ → ℝ := fun h t =>
    η t * ((J (t + h) - J t) (d h t) (V h t) / h)
  have hrel (h : ℝ) :
      (fun t => η t * ((J (t + h) - J t) (u (t + h)) (u (t + h)) / h))
        =ᵐ[volume] fun t => η t * ((J (t + h) - J t) (u t) (u (t + h)) / h) + G h t := by
    filter_upwards [hda h, hVa h] with t hd hv
    dsimp only [G]
    simp only [hd, hv, map_sub, sub_apply]
    ring
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      h ≠ 0 ∧ ∀ t ∈ tsupport η, t + h ∈ Icc lo hi :=
    eventually_mem_nhdsWithin.and
      ((support_shift_mem hηc hηs).filter_mono nhdsWithin_le_nhds)
  have hG (h : ℝ) (hh : h ≠ 0)
      (hs : ∀ t ∈ tsupport η, t + h ∈ Icc lo hi) :
      Integrable (G h) volume ∧ (∫ t, ‖G h t‖) ≤ B * L * ‖d h‖ * ‖V h‖ := by
    have hm : AEStronglyMeasurable (G h) volume := by
      have h₁ := borel_pair_aesm _ hJm (continuous_id.add_const h) (d h) (V h)
      have h₀ := borel_pair_aesm _ hJm continuous_id (d h) (V h)
      simp only [G, sub_apply]
      exact hη.aestronglyMeasurable.mul ((h₁.sub h₀).div₀ aestronglyMeasurable_const)
    have hbound (t : ℝ) : ‖G h t‖ ≤ (B * L) * (‖d h t‖ * ‖V h t‖) := by
      by_cases ht : t ∈ tsupport η
      · have ht' : t ∈ Icc lo hi := ⟨(hηs ht).1.le, (hηs ht).2.le⟩
        have hp := hJb t ht' (t + h) (hs t ht) (d h t) (V h t)
        simp only [add_sub_cancel_left] at hp
        have hn : |(J (t + h) - J t) (d h t) (V h t) / h| ≤ L * ‖d h t‖ * ‖V h t‖ := by
          rw [abs_div, div_le_iff₀ (abs_pos.mpr hh)]
          nlinarith [hp]
        dsimp only [G]
        rw [norm_mul, Real.norm_eq_abs ((J (t + h) - J t) (d h t) (V h t) / h)]
        calc
          _ ≤ B * (L * ‖d h t‖ * ‖V h t‖) := mul_le_mul (hB t) hn (abs_nonneg _) hB0
          _ = _ := by ring
      · simp only [G, image_eq_zero_of_notMem_tsupport ht, zero_mul, norm_zero]
        positivity
    have hi := (((Lp.memLp (d h)).norm.integrable_mul (Lp.memLp (V h)).norm).const_mul
      (B * L)).mono' hm (Eventually.of_forall hbound)
    refine ⟨hi, ?_⟩
    calc
      _ ≤ ∫ t, (B * L) * (‖d h t‖ * ‖V h t‖) := integral_mono hi.norm
        (((Lp.memLp (d h)).norm.integrable_mul (Lp.memLp (V h)).norm).const_mul (B * L)) hbound
      _ = (B * L) * ∫ t, ‖d h t‖ * ‖V h t‖ := integral_const_mul _ _
      _ ≤ (B * L) * (‖d h‖ * ‖V h‖) :=
        mul_le_mul_of_nonneg_left (norm_product_integral_le (d h) (V h)) (mul_nonneg hB0 hL)
      _ = _ := by ring
  have hVlim : Tendsto V (𝓝[≠] 0) (𝓝 U) := by
    have hc := (continuous_shift (p := 2) (by norm_num) (X := X)).comp
      (continuous_id.prodMk (continuous_const (y := U)))
    have hz : shift 0 U = U := by
      apply Lp.ext
      simpa only [add_zero] using shift_ae 0 U
    have ht : Tendsto (fun h => shift h U) (𝓝[≠] 0) (𝓝 (shift 0 U)) :=
      (hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    simpa only [hz] using ht
  have hdlim : Tendsto (fun h => ‖d h‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [d, sub_self, norm_zero] using (hVlim.sub_const U).norm
  have herr : Tendsto (fun h => B * L * ‖d h‖ * ‖V h‖) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero, zero_mul] using
      (tendsto_const_nhds.mul hdlim).mul hVlim.norm
  have hf : Integrable (fun t => η t * R t (u t) (u t)) volume := by
    have hm : AEStronglyMeasurable (fun t => η t * R t (U t) (U t)) volume :=
      hη.aestronglyMeasurable.mul (borel_pair_aesm _ hRm continuous_id U U)
    have hi := (((Lp.memLp U).norm.integrable_mul (Lp.memLp U).norm).const_mul
      (B * C)).mono' hm (ae_of_all _ fun t => by
        rw [norm_mul, Real.norm_eq_abs (R t (U t) (U t))]
        calc
          _ ≤ B * (C * ‖U t‖ * ‖U t‖) := mul_le_mul (hB t) (hRb _ _ _) (abs_nonneg _) hB0
          _ = _ := by simp only [Pi.mul_apply]; ring)
    apply hi.congr
    filter_upwards [hUa] with t ht
    rw [ht]
  refine ⟨?_, ?_⟩
  · filter_upwards [hbaseI, hsmall] with h hb hh
    exact (hb.add (hG h hh.1 hh.2).1).congr (hrel h).symm
  · have hlim := hbaseL.add herr
    simp only [add_zero] at hlim
    apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _)))
      _ hlim
    filter_upwards [hbaseI, hsmall] with h hb hh
    have hg := hG h hh.1 hh.2
    have he :
        (fun t => η t * ((J (t + h) - J t) (u (t + h)) (u (t + h)) / h - R t (u t) (u t)))
          =ᵐ[volume] fun t =>
            (η t * ((J (t + h) - J t) (u t) (u (t + h)) / h) -
              η t * R t (u t) (u t)) + G h t := by
      filter_upwards [hrel h] with t ht
      rw [mul_sub, ht]
      ring
    have heq := integral_congr_ae (he.fun_comp norm)
    simp only [Function.comp_apply] at heq
    rw [heq]
    calc
      _ ≤ ∫ t, ‖η t * ((J (t + h) - J t) (u t) (u (t + h)) / h) -
          η t * R t (u t) (u t)‖ + ‖G h t‖ :=
        integral_mono ((hb.sub hf).add hg.1).norm ((hb.sub hf).norm.add hg.1.norm)
          (fun t => norm_add_le _ _)
      _ = (∫ t, ‖η t * ((J (t + h) - J t) (u t) (u (t + h)) / h - R t (u t) (u t))‖) +
          ∫ t, ‖G h t‖ := by
        simpa only [Pi.sub_apply, mul_sub] using
          integral_add (hb.sub hf).norm hg.1.norm
      _ ≤ _ := add_le_add_right hg.2 _

end MeasureTheory
