/-
Copyright (c) 2026 Peng Lu and Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Peng Lu (Codex-assisted)
-/
import RicciFlow.Analysis.MeasureTheory.LocalizedQuadraticQuotient
import Mathlib.MeasureTheory.Function.LpSpace.ContinuousCompMeasurePreserving
import Mathlib.MeasureTheory.Group.Measure

/-! # Localized mass quotients paired with translated tests -/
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

private lemma pair_memLp {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    (u : Lp X 2 (volume : Measure ℝ)) (v : Lp Y 2 (volume : Measure ℝ)) :
    MemLp (fun t => (u t, v t)) 2 volume := by
  apply ((Lp.memLp u).norm.add (Lp.memLp v).norm).mono
    ((Lp.aestronglyMeasurable u).prodMk (Lp.aestronglyMeasurable v))
  filter_upwards with t
  simp only [Prod.norm_def, Pi.add_apply, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact max_le (le_add_of_nonneg_right (norm_nonneg _))
    (le_add_of_nonneg_left (norm_nonneg _))

private lemma bilin_quadratic_bound {X Y : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (R : X →L[ℝ] Y →L[ℝ] ℝ) {C : ℝ} (hC : 0 ≤ C)
    (hb : ∀ x y, |R x y| ≤ C * ‖x‖ * ‖y‖) (p q : X × Y) :
    |R p.1 p.2 - R q.1 q.2| ≤ C * (‖p‖ + ‖q‖) * dist p q := by
  have he : R p.1 p.2 - R q.1 q.2 = R (p.1 - q.1) p.2 + R q.1 (p.2 - q.2) := by
    simp only [map_sub, sub_apply]
    ring
  rw [he]
  calc
    _ ≤ |R (p.1 - q.1) p.2| + |R q.1 (p.2 - q.2)| := abs_add_le _ _
    _ ≤ C * ‖p.1 - q.1‖ * ‖p.2‖ + C * ‖q.1‖ * ‖p.2 - q.2‖ :=
      add_le_add (hb _ _) (hb _ _)
    _ ≤ C * ‖p - q‖ * ‖p‖ + C * ‖q‖ * ‖p - q‖ := by
      gcongr
      · exact norm_fst_le (p - q)
      · exact norm_snd_le p
      · exact norm_fst_le q
      · exact norm_snd_le (p - q)
    _ = C * (‖p‖ + ‖q‖) * dist p q := by rw [dist_eq_norm]; ring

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

/-- A translated L2 test preserves the localized two-sided mass quotient limit. -/
theorem localized_translated_bilinear_quotient
    {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (J R : ℝ → X →L[ℝ] Y →L[ℝ] ℝ)
    (hJm : @Measurable _ _ (borel _) (borel _)
      (fun p : ℝ × (X × Y) => J p.1 p.2.1 p.2.2))
    (hRm : @Measurable _ _ (borel _) (borel _)
      (fun p : ℝ × (X × Y) => R p.1 p.2.1 p.2.2))
    {C L lo hi : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hRb : ∀ t x y, |R t x y| ≤ C * ‖x‖ * ‖y‖)
    (hJb : ∀ s ∈ Icc lo hi, ∀ t ∈ Icc lo hi, ∀ x y,
      |(J t - J s) x y| ≤ L * |t - s| * ‖x‖ * ‖y‖)
    (hFTC : ∀ a ∈ Icc lo hi, ∀ b ∈ Icc lo hi, ∀ x y,
      J b x y - J a x y = ∫ r in a..b, R r x y)
    (η : ℝ → ℝ) (hη : Continuous η) (hηc : HasCompactSupport η)
    (hηs : tsupport η ⊆ Ioo lo hi)
    (u : Lp X 2 (volume : Measure ℝ)) (v : Lp Y 2 (volume : Measure ℝ)) :
    (∀ᶠ h : ℝ in 𝓝[≠] 0,
      Integrable (fun t => η t * ((J (t + h) - J t) (u t) (v (t + h)) / h)) volume) ∧
    Tendsto (fun h : ℝ => ∫ t,
      ‖η t * ((J (t + h) - J t) (u t) (v (t + h)) / h - R t (u t) (v t))‖)
      (𝓝[≠] 0) (𝓝 0) := by
  let : MeasurableSpace (X × Y) := borel _
  let : BorelSpace (X × Y) := ⟨rfl⟩
  let E : ℝ × (X × Y) → ℝ := fun p => J p.1 p.2.1 p.2.2
  let F : ℝ × (X × Y) → ℝ := fun p => R p.1 p.2.1 p.2.2
  let w := (pair_memLp u v).toLp (fun t => (u t, v t))
  have hw : w =ᵐ[volume] fun t => (u t, v t) := MemLp.coeFn_toLp _
  have hb := localized_quadratic_time_quotient E F
    (hRm.mono OpensMeasurableSpace.borel_le le_rfl) hC
    (fun t => by simp [F]) (fun t => bilin_quadratic_bound (R t) hC (hRb t))
    (fun a b ha hb x => hFTC a ha b hb x.1 x.2) η hη hηc hηs w
  let U : ℝ → ℝ → ℝ := fun h t => η t * ((J (t + h) - J t) (u t) (v t) / h)
  let T : ℝ → ℝ → ℝ := fun h t => η t * ((J (t + h) - J t) (u t) (v (t + h)) / h)
  let f : ℝ → ℝ := fun t => η t * R t (u t) (v t)
  have hU : ∀ᶠ h : ℝ in 𝓝[≠] 0, Integrable (U h) volume := by
    filter_upwards [hb.1] with h hh
    apply hh.congr
    filter_upwards [hw] with t ht
    simp only [E, U, ht, sub_apply]
  have hbase : Tendsto (fun h => ∫ t, ‖U h t - f t‖) (𝓝[≠] 0) (𝓝 0) := by
    apply hb.2.congr'
    filter_upwards with h
    apply integral_congr_ae
    filter_upwards [hw] with t ht
    simp only [E, F, U, f, ht, sub_apply, mul_sub]
  obtain ⟨B, hB0, hB⟩ := compact_weight_bound hη hηc
  have hf : Integrable f volume := by
    have hm := hη.aestronglyMeasurable.mul
      (borel_pair_aesm _ hRm continuous_id u v)
    apply (((Lp.memLp u).norm.integrable_mul (Lp.memLp v).norm).const_mul (B * C)).mono' hm
    filter_upwards with t
    change ‖η t * R t (u t) (v t)‖ ≤ _
    rw [norm_mul, Real.norm_eq_abs (R t (u t) (v t))]
    calc
      _ ≤ B * (C * ‖u t‖ * ‖v t‖) := mul_le_mul (hB t) (hRb _ _ _) (abs_nonneg _) hB0
      _ = _ := by simp only [Pi.mul_apply]; ring
  let d : ℝ → Lp Y 2 (volume : Measure ℝ) := fun h => shift h v - v
  let G : ℝ → ℝ → ℝ := fun h t => η t * ((J (t + h) - J t) (u t) (d h t) / h)
  have hd (h : ℝ) : d h =ᵐ[volume] fun t => v (t + h) - v t := by
    filter_upwards [Lp.coeFn_sub (shift h v) v, shift_ae h v] with t he hs
    simpa only [d, Pi.sub_apply, hs] using he
  have hrel (h : ℝ) : T h =ᵐ[volume] fun t => U h t + G h t := by
    filter_upwards [hd h] with t he
    dsimp only [T, U, G]
    rw [he, map_sub]
    ring
  have hsmall : ∀ᶠ h : ℝ in 𝓝[≠] 0,
      h ≠ 0 ∧ ∀ t ∈ tsupport η, t + h ∈ Icc lo hi :=
    eventually_mem_nhdsWithin.and
      ((support_shift_mem hηc hηs).filter_mono nhdsWithin_le_nhds)
  have hG (h : ℝ) (hh : h ≠ 0)
      (hs : ∀ t ∈ tsupport η, t + h ∈ Icc lo hi) :
      Integrable (G h) volume ∧ (∫ t, ‖G h t‖) ≤ B * L * ‖u‖ * ‖d h‖ := by
    have hm : AEStronglyMeasurable (G h) volume := by
      have h₁ := borel_pair_aesm _ hJm (continuous_id.add_const h) u (d h)
      have h₀ := borel_pair_aesm _ hJm continuous_id u (d h)
      simp only [G, sub_apply]
      exact hη.aestronglyMeasurable.mul ((h₁.sub h₀).div₀ aestronglyMeasurable_const)
    have hbound (t : ℝ) : ‖G h t‖ ≤ (B * L) * (‖u t‖ * ‖d h t‖) := by
      by_cases ht : t ∈ tsupport η
      · have ht' : t ∈ Icc lo hi := ⟨(hηs ht).1.le, (hηs ht).2.le⟩
        have hp := hJb t ht' (t + h) (hs t ht) (u t) (d h t)
        simp only [add_sub_cancel_left] at hp
        have hn : |(J (t + h) - J t) (u t) (d h t) / h| ≤ L * ‖u t‖ * ‖d h t‖ := by
          rw [abs_div, div_le_iff₀ (abs_pos.mpr hh)]
          nlinarith [hp]
        dsimp only [G]
        rw [norm_mul, Real.norm_eq_abs ((J (t + h) - J t) (u t) (d h t) / h)]
        calc
          _ ≤ B * (L * ‖u t‖ * ‖d h t‖) := mul_le_mul (hB t) hn (abs_nonneg _) hB0
          _ = _ := by ring
      · simp only [G, image_eq_zero_of_notMem_tsupport ht, zero_mul, norm_zero]
        positivity
    have hi := (((Lp.memLp u).norm.integrable_mul (Lp.memLp (d h)).norm).const_mul
      (B * L)).mono' hm (Eventually.of_forall hbound)
    refine ⟨hi, ?_⟩
    calc
      _ ≤ ∫ t, (B * L) * (‖u t‖ * ‖d h t‖) := integral_mono hi.norm
        (((Lp.memLp u).norm.integrable_mul (Lp.memLp (d h)).norm).const_mul (B * L)) hbound
      _ = (B * L) * ∫ t, ‖u t‖ * ‖d h t‖ := integral_const_mul _ _
      _ ≤ (B * L) * (‖u‖ * ‖d h‖) :=
        mul_le_mul_of_nonneg_left (norm_product_integral_le u (d h)) (mul_nonneg hB0 hL)
      _ = _ := by ring
  have hdlim : Tendsto (fun h => ‖d h‖) (𝓝[≠] 0) (𝓝 0) := by
    have hc := (continuous_shift (p := 2) (by norm_num) (X := Y)).comp
      (continuous_id.prodMk (continuous_const (y := v)))
    have hz : shift 0 v = v := by
      apply Lp.ext
      simpa only [add_zero] using shift_ae 0 v
    simpa only [d, Function.comp_apply, id_eq, hz, sub_self, norm_zero] using
      (((hc.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds).sub_const v).norm
  have hlim : Tendsto (fun h => (∫ t, ‖U h t - f t‖) + B * L * ‖u‖ * ‖d h‖)
      (𝓝[≠] 0) (𝓝 0) := by
    simpa only [mul_zero, add_zero] using hbase.add (tendsto_const_nhds.mul hdlim)
  refine ⟨?_, ?_⟩
  · filter_upwards [hU, hsmall] with h hu hh
    exact (hu.add (hG h hh.1 hh.2).1).congr (hrel h).symm
  · apply squeeze_zero' (Eventually.of_forall (fun _ => integral_nonneg (fun _ => norm_nonneg _)))
      _ hlim
    filter_upwards [hU, hsmall] with h hu hh
    have hg := hG h hh.1 hh.2
    have he : (fun t => η t * ((J (t + h) - J t) (u t) (v (t + h)) / h - R t (u t) (v t)))
        =ᵐ[volume] fun t => (U h t - f t) + G h t := by
      filter_upwards [hrel h] with t ht
      change T h t = U h t + G h t at ht
      dsimp only [T] at ht
      dsimp only [f]
      rw [mul_sub, ht]
      ring
    have heq := integral_congr_ae (he.fun_comp norm)
    simp only [Function.comp_apply] at heq
    rw [heq]
    calc
      _ ≤ ∫ t, ‖U h t - f t‖ + ‖G h t‖ :=
        integral_mono ((hu.sub hf).add hg.1).norm
          ((hu.sub hf).norm.add hg.1.norm) (fun t => norm_add_le _ _)
      _ = (∫ t, ‖U h t - f t‖) + ∫ t, ‖G h t‖ :=
        integral_add (hu.sub hf).norm hg.1.norm
      _ ≤ _ := add_le_add_right hg.2 _

end MeasureTheory
