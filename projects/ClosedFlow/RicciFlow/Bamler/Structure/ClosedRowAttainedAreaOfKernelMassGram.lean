/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import RicciFlow.Bamler.Structure.ClosedRowAttainedAreaOfKernelMassAssembly
import RicciFlow.Geometry.Operator.Gradient.FamilyContinuity
import RicciFlow.Analysis.Heat.Evolving.KernelWeakContinuity
import RicciFlow.Geometry.Flow.RicciFlow.HeatKernel

/-! # Good Gram times on late rows

Proof of `ClosedRowGramGoodTimesStatement`: the Gram entries are jointly
continuous on the band, so their conjugate deviations are continuous in time;
Markov in time against the strong-splitting Gram error and Markov in space
give the good times and the exceptional Gram sets.
-/
set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory Manifold DifferentialGeometry
open DifferentialGeometry.CheegerGromovCompactness DifferentialGeometry.Geometry.Operator
open DifferentialGeometry.Integral.Measure
open RicciFlow.Analysis.Heat.Evolving RicciFlow.Bamler.Entropy RicciFlow.Analysis.Integral
open scoped Manifold ContDiff ENNReal NNReal Topology
universe u uE
namespace RicciFlow.Bamler.Structure
attribute [local instance] PointedFlowData.topology PointedFlowData.charted
  PointedFlowData.smooth PointedFlowData.sigmaCompact PointedFlowData.t2
  PointedFlowData.t2TangentBundle ClosedUnitRicciSource.compact ClosedUnitRicciSource.connected
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : MeasurableSpace X.data.M :=
  borel _
private local instance {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (X : ClosedUnitRicciSource.{u} E) : BorelSpace X.data.M := ⟨rfl⟩

/-- Markov on `(-2,-1)` for a continuous profile. -/
theorem volume_ge_inter_Ioo_le {F : ℝ → ℝ} (hF : ContinuousOn F (Icc (-2 : ℝ) (-1)))
    {c B : ℝ} (hc : 0 < c)
    (hB : ∫⁻ t in Ioo (-2 : ℝ) (-1), ENNReal.ofReal (F t) ≤ ENNReal.ofReal B) :
    volume ({t | c ≤ F t} ∩ Ioo (-2 : ℝ) (-1)) ≤ ENNReal.ofReal (B / c) := by
  have hm : AEMeasurable (fun t => ENNReal.ofReal (F t)) (volume.restrict (Ioo (-2 : ℝ) (-1))) :=
    ENNReal.measurable_ofReal.comp_aemeasurable
      ((hF.mono Ioo_subset_Icc_self).aemeasurable measurableSet_Ioo)
  have h1 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal c)
  have h2 : volume ({t | c ≤ F t} ∩ Ioo (-2 : ℝ) (-1)) ≤
      volume.restrict (Ioo (-2 : ℝ) (-1)) {t | ENNReal.ofReal c ≤ ENNReal.ofReal (F t)} :=
    (measure_mono (inter_subset_inter_left _ fun t ht => ENNReal.ofReal_le_ofReal ht)).trans
      (Measure.le_restrict_apply _ _)
  rw [ENNReal.ofReal_div_of_pos hc, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using hc))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  calc _ ≤ ENNReal.ofReal c * volume.restrict (Ioo (-2 : ℝ) (-1))
        {t | ENNReal.ofReal c ≤ ENNReal.ofReal (F t)} := by gcongr
    _ ≤ _ := h1.trans hB

section Row
variable {E : Type uE} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Polarization of a Gram entry. -/
theorem closedRowGram_eq_polar (X : ClosedUnitRicciSource.{u} E)
    (y : Fin 2 → ℝ → X.data.M → ℝ) (t : ℝ) (a b : Fin 2) (x : X.data.M)
    (ha : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y a t) x)
    (hb : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, ℝ) (y b t) x) :
    closedRowGram X y t a b x =
      ((X.data.S.base.metric t).inner x
          (gradientFun (X.data.S.base.metric t) (fun x => y a t x + y b t x) x)
          (gradientFun (X.data.S.base.metric t) (fun x => y a t x + y b t x) x) -
        closedRowGram X y t a a x - closedRowGram X y t b b x) / 2 := by
  unfold closedRowGram
  rw [gradientFun_add _ ha hb]
  have hs := (X.data.S.base.metric t).symm x (gradientFun (X.data.S.base.metric t) (y b t) x)
    (gradientFun (X.data.S.base.metric t) (y a t) x)
  simp only [map_add, add_apply]
  linarith

/-- Gram entries are jointly continuous on a common time set of the band and the slab. -/
theorem closedRowGram_continuousOn {X : ClosedUnitRicciSource.{u} E} {δ : ℝ}
    {y : Fin 2 → ℝ → X.data.M → ℝ}
    (hreg : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    {J : Set ℝ} (hJb : J ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1))
    (hJk : J ⊆ Icc X.kernelStart 0) (a b : Fin 2) :
    ContinuousOn (fun p : ℝ × X.data.M => closedRowGram X y p.1 a b p.2) (J ×ˢ univ) := by
  have hg := (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular
    hreg).contMDiffOn.mono (prod_mono hJk subset_rfl)
  have hya := (hy.smooth a).mono (prod_mono hJb subset_rfl)
  have hyb := (hy.smooth b).mono (prod_mono hJb subset_rfl)
  have hsum : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, E)) 𝓘(ℝ, ℝ) ∞
      (Function.uncurry fun t x => y a t x + y b t x) (J ×ˢ univ) := hya.add hyb
  have c1 := gradient_norm_sq_continuousOn_family _ hg _ hsum
  have c2 := gradient_norm_sq_continuousOn_family _ hg _ hya
  have c3 := gradient_norm_sq_continuousOn_family _ hg _ hyb
  refine (((c1.sub c2).sub c3).div_const 2).congr fun p hp => ?_
  have hda := (splitting_component_contMDiff (hy.smooth a) (hJb hp.1)).mdifferentiableAt
    (x := p.2) (by simp)
  have hdb := (splitting_component_contMDiff (hy.smooth b) (hJb hp.1)).mdifferentiableAt
    (x := p.2) (by simp)
  exact closedRowGram_eq_polar X y p.1 a b p.2 hda hdb

/-- The kernel contract at pole time zero. -/
theorem ClosedUnitRicciSource.isKernel_zero {X : ClosedUnitRicciSource.{u} E}
    (htime : X.time = 0) :
    IsEvolvingHeatKernel X.data.S.base.metric X.kernelStart 0 X.kernel := by
  have hK := X.isKernel
  rw [htime] at hK
  exact hK

/-- Conjugate Gram deviations are continuous in time on `[-2,-1]` for `δ ≤ 1/4`. -/
theorem closedRow_gramDeviation_continuousOn {X : ClosedUnitRicciSource.{u} E} {δ : ℝ}
    {y : Fin 2 → ℝ → X.data.M → ℝ} (htime : X.time = 0) (hδ : 0 < δ) (hδ4 : δ ≤ 1 / 4)
    (hstart : X.kernelStart ≤ splittingStart 0 δ 1)
    (hreg : Icc X.kernelStart 0 ⊆ X.domain.regular)
    (hy : IsStrongSplittingMap X.data.S.base.metric X.kernel 0 δ 1 X.data.basepoint y)
    (a b : Fin 2) :
    ContinuousOn (fun t => ∫ x, |closedRowGram X y t a b x - (if a = b then 1 else 0)|
      ∂closedRowConjugate X t) (Icc (-2 : ℝ) (-1)) := by
  have hJb : Icc (-2 : ℝ) (-1) ⊆ Icc (splittingStart 0 δ 1) (splittingEnd 0 δ 1) := by
    intro t ht
    have h1 := mem_band_of_mem_Ioo hδ hδ4 (t := -3 / 2) ⟨by norm_num, by norm_num⟩
    have hi : 4 ≤ δ⁻¹ := (le_inv_comm₀ (by norm_num) hδ).2
      (by rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]; exact hδ4)
    simp only [splittingStart, splittingEnd, one_pow, mul_one, zero_sub] at h1 ⊢
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hk : X.kernelStart < -2 := by
    have := (hJb ⟨le_rfl, by norm_num⟩).1
    have hi : 4 ≤ δ⁻¹ := (le_inv_comm₀ (by norm_num) hδ).2
      (by rw [show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]; exact hδ4)
    simp only [splittingStart, one_pow, mul_one, zero_sub] at hstart
    linarith
  have hJk : Icc (-2 : ℝ) (-1) ⊆ Icc X.kernelStart 0 := fun t ht =>
    ⟨hk.le.trans ht.1, ht.2.trans (by norm_num)⟩
  have hc := closedRowGram_continuousOn hreg hy hJb hJk a b
  have hf : ContinuousOn (Function.uncurry fun t x =>
      |closedRowGram X y t a b x - (if a = b then 1 else 0)|) (Icc (-2 : ℝ) (-1) ×ˢ univ) :=
    (hc.sub continuousOn_const).abs
  exact (ClosedUnitRicciSource.isKernel_zero htime).continuousOn_conjugate_moving_integral
    (X.data.isSolution.smoothMetric.locallySmoothOn_of_subset_regular hreg)
    (hk.trans (by norm_num)) le_rfl X.data.basepoint hJk _ hf

/-- Markov in space for a continuous nonnegative function and a probability. -/
theorem measure_quarter_lt_le {M : Type*} [TopologicalSpace M] [CompactSpace M]
    [MeasurableSpace M] [BorelSpace M] {ν : Measure M} [IsProbabilityMeasure ν]
    {φ : M → ℝ} (hφ : Continuous φ) (hφ0 : ∀ x, 0 ≤ φ x) :
    ν {x | 1 / 4 < φ x} ≤ ENNReal.ofReal (4 * ∫ x, φ x ∂ν) := by
  have hint : Integrable φ ν := by
    obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
    exact Integrable.of_bound hφ.aestronglyMeasurable B (ae_of_all _ fun x => hB x (mem_univ x))
  have hm : AEMeasurable (fun x => ENNReal.ofReal (φ x)) ν :=
    (ENNReal.measurable_ofReal.comp hφ.measurable).aemeasurable
  have h1 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (1 / 4))
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hφ0)] at h1
  have h2 : ν {x | 1 / 4 < φ x} ≤ ν {x | ENNReal.ofReal (1 / 4) ≤ ENNReal.ofReal (φ x)} :=
    measure_mono fun x hx => ENNReal.ofReal_le_ofReal (le_of_lt hx)
  have h3 : ENNReal.ofReal (1 / 4) * ν {x | 1 / 4 < φ x} ≤ ENNReal.ofReal (∫ x, φ x ∂ν) :=
    (by gcongr : _ ≤ ENNReal.ofReal (1 / 4) * _).trans h1
  have hI : 0 ≤ ∫ x, φ x ∂ν := integral_nonneg hφ0
  rw [ENNReal.ofReal_mul (by norm_num)]
  calc ν {x | 1 / 4 < φ x} = ENNReal.ofReal 4 * (ENNReal.ofReal (1 / 4) * ν {x | 1 / 4 < φ x}) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul (by norm_num)]; norm_num
    _ ≤ _ := by gcongr

end Row

/-- Good Gram times on late rows. -/
theorem closedRowGramGoodTimes : ClosedRowGramGoodTimesStatement.{u, uE} := by
  intro E _ _ _ _ A X δ y htime hδ hδ0 hstart hreg _ hy _ η hη
  set c : ℝ := η / 16 with hc_def
  have hc : 0 < c := by positivity
  have hev : ∀ᶠ i in atTop, δ i ≤ min (1 / 4) (η * c / 4) :=
    hδ0.eventually (Iic_mem_nhds (lt_min (by norm_num) (by positivity)))
  filter_upwards [hev] with i hi
  have hi4 : δ i ≤ 1 / 4 := hi.trans (min_le_left _ _)
  have hic : δ i ≤ η * c / 4 := hi.trans (min_le_right _ _)
  set F : Fin 2 → Fin 2 → ℝ → ℝ := fun a b t => ∫ x,
    |closedRowGram (X i) (y i) t a b x - (if a = b then 1 else 0)| ∂closedRowConjugate (X i) t
  have hFc : ∀ a b, ContinuousOn (F a b) (Icc (-2 : ℝ) (-1)) := fun a b =>
    closedRow_gramDeviation_continuousOn (htime i) (hδ i) hi4 (hstart i) (hreg i) (hy i) a b
  have hband : ∀ t ∈ Ioo (-2 : ℝ) (-1),
      t ∈ Icc (splittingStart 0 (δ i) 1) (splittingEnd 0 (δ i) 1) := fun t ht =>
    mem_band_of_mem_Ioo (hδ i) hi4 ht
  have hcont : ∀ t ∈ Ioo (-2 : ℝ) (-1), ∀ a b,
      Continuous fun x => closedRowGram (X i) (y i) t a b x := by
    intro t ht a b
    have hJ : ({t} : Set ℝ) ⊆ Icc (splittingStart 0 (δ i) 1) (splittingEnd 0 (δ i) 1) :=
      singleton_subset_iff.2 (hband t ht)
    have hk : ({t} : Set ℝ) ⊆ Icc (X i).kernelStart 0 := by
      refine singleton_subset_iff.2 ⟨(hstart i).trans (hband t ht).1, by linarith [ht.2]⟩
    have hj := closedRowGram_continuousOn (hreg i) (hy i) hJ hk a b
    rw [← continuousOn_univ]
    exact hj.comp (continuous_const.prodMk continuous_id).continuousOn
      fun x _ => ⟨rfl, mem_univ x⟩
  have hFl : ∀ a b, ∫⁻ t in Ioo (-2 : ℝ) (-1), ENNReal.ofReal (F a b t) ≤
      ENNReal.ofReal (δ i) := by
    intro a b
    have hprob : ∀ t ∈ Ioo (-2 : ℝ) (-1), IsProbabilityMeasure (closedRowConjugate (X i) t) :=
      fun t ht => closedRowConjugate_isProbability (htime i) (hstart i) (hband t ht) (hδ i)
    have heq : ∀ t ∈ Ioo (-2 : ℝ) (-1), ENNReal.ofReal (F a b t) = ∫⁻ x, ENNReal.ofReal
        |closedRowGram (X i) (y i) t a b x - (if a = b then 1 else 0)|
          ∂closedRowConjugate (X i) t := by
      intro t ht
      have := hprob t ht
      have hφ : Continuous fun x =>
          |closedRowGram (X i) (y i) t a b x - (if a = b then 1 else 0)| :=
        ((hcont t ht a b).sub continuous_const).abs
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hφ.continuousOn
      exact ofReal_integral_eq_lintegral_ofReal
        (Integrable.of_bound hφ.aestronglyMeasurable B (ae_of_all _ fun x => hB x (mem_univ x)))
        (ae_of_all _ fun x => abs_nonneg _)
    have hgram := (hy i).gram a b
    unfold splittingGramError at hgram
    rw [inv_one, one_pow, ENNReal.ofReal_one, one_mul] at hgram
    rw [setLIntegral_congr_fun measurableSet_Ioo heq]
    refine le_trans (lintegral_mono_set fun t ht => hband t ht) ?_
    exact hgram
  have hM : ∀ a b, volume ({t | c ≤ F a b t} ∩ Ioo (-2 : ℝ) (-1)) ≤
      ENNReal.ofReal (δ i / c) := fun a b => volume_ge_inter_Ioo_le (hFc a b) hc (hFl a b)
  refine ⟨{t | t ∈ Ioo (-2 : ℝ) (-1) ∧ ∀ a b, F a b t < c}, fun t ht => ht.1, ?_, ?_⟩
  · have hsub : Ioo (-2 : ℝ) (-1) \ {t | t ∈ Ioo (-2 : ℝ) (-1) ∧ ∀ a b, F a b t < c} ⊆
        ⋃ p : Fin 2 × Fin 2, {t | c ≤ F p.1 p.2 t} ∩ Ioo (-2 : ℝ) (-1) := by
      rintro t ⟨ht, hnot⟩
      have : ∃ a b, c ≤ F a b t := by
        by_contra hcon
        simp only [not_exists, not_le] at hcon
        exact hnot ⟨ht, hcon⟩
      obtain ⟨a, b, hab⟩ := this
      exact mem_iUnion.2 ⟨(a, b), hab, ht⟩
    calc _ ≤ _ := measure_mono hsub
      _ ≤ ∑ p : Fin 2 × Fin 2, volume ({t | c ≤ F p.1 p.2 t} ∩ Ioo (-2 : ℝ) (-1)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _p : Fin 2 × Fin 2, ENNReal.ofReal (δ i / c) :=
          Finset.sum_le_sum fun p _ => hM p.1 p.2
      _ = ENNReal.ofReal (4 * (δ i / c)) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
            nsmul_eq_mul, ENNReal.ofReal_mul (by norm_num)]
          norm_num
      _ ≤ ENNReal.ofReal η := by
          apply ENNReal.ofReal_le_ofReal
          rw [mul_div_assoc', div_le_iff₀ hc]
          linarith
  · rintro t ⟨ht, htc⟩
    have hprob := closedRowConjugate_isProbability (htime i) (hstart i) (hband t ht) (hδ i)
    refine ⟨⋃ p : Fin 2 × Fin 2, {x | 1 / 4 <
        |closedRowGram (X i) (y i) t p.1 p.2 x - (if p.1 = p.2 then 1 else 0)|}, ?_, ?_, ?_⟩
    · exact MeasurableSet.iUnion fun p => measurableSet_lt measurable_const
        (((hcont t ht p.1 p.2).sub continuous_const).abs.measurable)
    · calc _ ≤ ∑ p : Fin 2 × Fin 2, closedRowConjugate (X i) t {x | 1 / 4 <
              |closedRowGram (X i) (y i) t p.1 p.2 x - (if p.1 = p.2 then 1 else 0)|} :=
            measure_iUnion_fintype_le _ _
        _ ≤ ∑ _p : Fin 2 × Fin 2, ENNReal.ofReal (4 * c) := by
            refine Finset.sum_le_sum fun p _ => ?_
            refine (measure_quarter_lt_le (φ := fun x =>
              |closedRowGram (X i) (y i) t p.1 p.2 x - (if p.1 = p.2 then 1 else 0)|)
              ((hcont t ht p.1 p.2).sub continuous_const).abs
              fun x => abs_nonneg _).trans (ENNReal.ofReal_le_ofReal ?_)
            change 4 * F p.1 p.2 t ≤ 4 * c
            linarith [htc p.1 p.2]
        _ = ENNReal.ofReal η := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
              nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by norm_num)]
            congr 1
            rw [hc_def]; push_cast; ring
    · intro x hx a b
      simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_lt] at hx
      exact hx (a, b)

end RicciFlow.Bamler.Structure
