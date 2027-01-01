/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Claude-assisted)
-/
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Regular
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Lebesgue.Markov
import Mathlib.MeasureTheory.Integral.Prod

/-! # Area from a translation-controlled planar measure

Pure measure theory on `ℝ × ℝ` for the good-fiber note (attained-area route):
a finite measure of total mass at most one whose distributional first
derivatives are bounded on unit tests is almost translation invariant, and
then every set whose open neighborhoods carry mass at least `m` has Lebesgue
outer measure at least `m d² / 4` with `d = m / (4 (C + 1))`.
A slice lemma converts uniform slice areas into product outer measure.
-/

set_option autoImplicit false
noncomputable section
open Set MeasureTheory Filter Function
open scoped ENNReal NNReal Topology ContDiff

namespace RicciFlow.Analysis.Integral

/-- Smooth compactly supported planar tests with values in the unit interval. -/
def IsPlanarUnitTest (ψ : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ∞ ψ ∧ HasCompactSupport ψ ∧ ∀ z, ψ z ∈ Icc (0 : ℝ) 1

/-- Translates of unit tests are unit tests. -/
theorem IsPlanarUnitTest.comp_add {ψ : ℝ × ℝ → ℝ} (hψ : IsPlanarUnitTest ψ) (h : ℝ × ℝ) :
    IsPlanarUnitTest (fun z => ψ (z + h)) :=
  ⟨hψ.1.comp (contDiff_id.add contDiff_const),
    hψ.2.1.comp_homeomorph (Homeomorph.addRight h), fun _ => hψ.2.2 _⟩

/-- A unit test is integrable against a finite measure. -/
theorem IsPlanarUnitTest.integrable {ψ : ℝ × ℝ → ℝ} (hψ : IsPlanarUnitTest ψ)
    (μ : Measure (ℝ × ℝ)) [IsFiniteMeasure μ] : Integrable ψ μ :=
  Integrable.of_bound hψ.1.continuous.aestronglyMeasurable 1
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨by linarith [(hψ.2.2 z).1], (hψ.2.2 z).2⟩)

/-- One-direction translation estimate from a derivative bound on unit tests. -/
theorem planar_translate_sub_le {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {C : ℝ}
    {v : ℝ × ℝ}
    (hd : ∀ ψ, IsPlanarUnitTest ψ → |∫ z, fderiv ℝ ψ z v ∂μ| ≤ C)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsPlanarUnitTest ψ) (s : ℝ) :
    |∫ z, ψ (z + s • v) ∂μ - ∫ z, ψ z ∂μ| ≤ C * |s| := by
  have hdiff : Differentiable ℝ ψ := hψ.1.differentiable (by simp)
  obtain ⟨B, hB⟩ := (hψ.1.continuous_fderiv (by simp)).bounded_above_of_compact_support
    (hψ.2.1.fderiv (𝕜 := ℝ))
  have hderiv : ∀ r : ℝ, HasDerivAt (fun r => ∫ z, ψ (z + r • v) ∂μ)
      (∫ z, fderiv ℝ ψ (z + r • v) v ∂μ) r := by
    intro r
    have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (𝕜 := ℝ) (μ := μ) (x₀ := r)
      (F := fun r z => ψ (z + r • v)) (F' := fun r z => fderiv ℝ ψ (z + r • v) v)
      (bound := fun _ => B * ‖v‖) univ_mem
      (Eventually.of_forall fun r' =>
        (by have := hψ.1.continuous; fun_prop :
          Continuous fun z => ψ (z + r' • v)).aestronglyMeasurable)
      ((hψ.comp_add (r • v)).integrable μ)
      (((hψ.1.continuous_fderiv (by simp)).comp
        (continuous_id.add continuous_const)).clm_apply continuous_const).aestronglyMeasurable
      (ae_of_all _ fun z r' _ =>
        ((fderiv ℝ ψ (z + r' • v)).le_opNorm v).trans
          (mul_le_mul_of_nonneg_right (hB _) (norm_nonneg v)))
      (integrable_const _)
      (ae_of_all _ fun z r' _ => by
        have h1 : HasDerivAt (fun r : ℝ => z + r • v) v r' := by
          simpa using ((hasDerivAt_id r').smul_const v).const_add z
        exact (hdiff (z + r' • v)).hasFDerivAt.comp_hasDerivAt r' h1)
    exact key.2
  have hbound : ∀ r : ℝ, ‖∫ z, fderiv ℝ ψ (z + r • v) v ∂μ‖ ≤ C := by
    intro r
    have := hd _ (hψ.comp_add (r • v))
    simp only [fderiv_comp_add_right] at this
    simpa [Real.norm_eq_abs] using this
  have hmv := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun r => ∫ z, ψ (z + r • v) ∂μ) (s := univ)
    (fun r _ => (hderiv r).hasDerivWithinAt) (fun r _ => hbound r) convex_univ
    (mem_univ 0) (mem_univ s)
  simpa [Real.norm_eq_abs] using hmv

/-- Two-direction translation estimate from derivative bounds on unit tests. -/
theorem planar_translate_sub_le_two {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ] {C : ℝ}
    (hd₁ : ∀ ψ, IsPlanarUnitTest ψ → |∫ z, fderiv ℝ ψ z (1, 0) ∂μ| ≤ C)
    (hd₂ : ∀ ψ, IsPlanarUnitTest ψ → |∫ z, fderiv ℝ ψ z (0, 1) ∂μ| ≤ C)
    {ψ : ℝ × ℝ → ℝ} (hψ : IsPlanarUnitTest ψ) (h : ℝ × ℝ) :
    |∫ z, ψ (z + h) ∂μ - ∫ z, ψ z ∂μ| ≤ C * (|h.1| + |h.2|) := by
  have e : ∀ z : ℝ × ℝ, z + h = (z + h.2 • ((0 : ℝ), (1 : ℝ))) + h.1 • ((1 : ℝ), (0 : ℝ)) := by
    intro z; ext <;> simp [add_comm]
  have a1 := planar_translate_sub_le hd₂ (hψ.comp_add (h.1 • ((1 : ℝ), (0 : ℝ)))) h.2
  have a2 := planar_translate_sub_le hd₁ hψ h.1
  simp only [← e] at a1
  calc |∫ z, ψ (z + h) ∂μ - ∫ z, ψ z ∂μ|
      = |(∫ z, ψ (z + h) ∂μ - ∫ z, ψ (z + h.1 • ((1 : ℝ), (0 : ℝ))) ∂μ) +
          (∫ z, ψ (z + h.1 • ((1 : ℝ), (0 : ℝ))) ∂μ - ∫ z, ψ z ∂μ)| := by
          congr 1; ring
    _ ≤ C * |h.2| + C * |h.1| := (abs_add_le _ _).trans (add_le_add a1 a2)
    _ = C * (|h.1| + |h.2|) := by ring

/-- A translation-controlled planar measure of mass at most one gives area:
if every open neighborhood of `A` carries mass at least `m`, then
`A` has Lebesgue outer measure at least `m d² / 4`, `d = m / (4 (C + 1))`. -/
theorem le_volume_of_planar_translation {μ : Measure (ℝ × ℝ)} [IsFiniteMeasure μ]
    (hμ : μ univ ≤ 1) {C m : ℝ} (hC : 0 ≤ C) (hm : 0 < m)
    (htr : ∀ ψ, IsPlanarUnitTest ψ → ∀ h : ℝ × ℝ,
      |∫ z, ψ (z + h) ∂μ - ∫ z, ψ z ∂μ| ≤ C * (|h.1| + |h.2|))
    {A : Set (ℝ × ℝ)} (hA : ∀ O, IsOpen O → A ⊆ O → ENNReal.ofReal m ≤ μ O) :
    ENNReal.ofReal (m / 4 * (m / (4 * (C + 1))) ^ 2) ≤ volume A := by
  set d := m / (4 * (C + 1)) with hd_def
  have hd0 : 0 < d := by positivity
  have hCd : 2 * C * d ≤ m / 2 := by
    rw [hd_def]
    have : 2 * C * (m / (4 * (C + 1))) = m / 2 * (C / (C + 1)) := by
      field_simp; ring
    rw [this]
    have : C / (C + 1) ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
    nlinarith
  rw [A.measure_eq_iInf_isOpen]
  refine le_iInf₂ fun O hAO => le_iInf fun hO => ?_
  have hmO : ENNReal.ofReal (3 * m / 4) < μ O :=
    lt_of_lt_of_le (ENNReal.ofReal_lt_ofReal_iff'.2 ⟨by linarith, hm⟩) (hA O hO hAO)
  obtain ⟨K, hKO, hK, hμK⟩ := hO.exists_lt_isCompact hmO
  obtain ⟨V, hV, hKV, hVO, hVc⟩ := exists_open_between_and_isCompact_closure hK hO hKO
  obtain ⟨ψ, hψs, hψr, hψsupp, hψ1⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤) hV hK.isClosed hKV
  have hψ : IsPlanarUnitTest ψ := by
    refine ⟨hψs, ?_, fun z => hψr (mem_range_self z)⟩
    change IsCompact (closure (support ψ))
    rw [hψsupp]; exact hVc
  have hψK : μ.real K ≤ ∫ z, ψ z ∂μ := by
    rw [← integral_indicator_one hK.measurableSet]
    refine integral_mono ((integrable_const 1).indicator hK.measurableSet)
      (hψ.integrable μ) fun z => ?_
    by_cases hz : z ∈ K
    · simp [hz, ((hψ1 z).1 hz)]
    · simp [hz, (hψ.2.2 z).1]
  have hK34 : 3 * m / 4 ≤ μ.real K := by
    have := (ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ K)).1 hμK.le
    simpa [measureReal_def] using this
  set Q : Set (ℝ × ℝ) := Icc 0 d ×ˢ Icc 0 d with hQ
  have hpre : ∀ h : ℝ × ℝ, MeasurableSet {z : ℝ × ℝ | z + h ∈ O} := fun h =>
    hO.measurableSet.preimage (measurable_add_const h)
  have hslice : ∀ h ∈ Q, ENNReal.ofReal (m / 4) ≤ μ {z | z + h ∈ O} := by
    intro h hh
    have h1 : |h.1| ≤ d := by rw [abs_of_nonneg hh.1.1]; exact hh.1.2
    have h2 : |h.2| ≤ d := by rw [abs_of_nonneg hh.2.1]; exact hh.2.2
    have htr' := (abs_le.1 (htr ψ hψ h)).1
    have hup : ∫ z, ψ (z + h) ∂μ ≤ μ.real {z | z + h ∈ O} := by
      rw [← integral_indicator_one (hpre h)]
      refine integral_mono ((hψ.comp_add h).integrable μ)
        ((integrable_const 1).indicator (hpre h)) fun z => ?_
      by_cases hz : z + h ∈ O
      · rw [indicator_of_mem (show z ∈ {z : ℝ × ℝ | z + h ∈ O} from hz)]
        exact (hψ.2.2 _).2
      · have : z + h ∉ support ψ := fun hs => hz (hVO (subset_closure (hψsupp ▸ hs)))
        rw [indicator_of_notMem (show z ∉ {z : ℝ × ℝ | z + h ∈ O} from hz)]
        exact (notMem_support.1 this).le
    have hCh : C * (|h.1| + |h.2|) ≤ 2 * C * d := by nlinarith
    rw [ENNReal.ofReal_le_iff_le_toReal (measure_ne_top μ _)]
    change m / 4 ≤ μ.real {z | z + h ∈ O}
    linarith
  have hfub : ∫⁻ h in Q, μ {z | z + h ∈ O} ≤ volume O := by
    have hmeas : Measurable (uncurry fun (h : ℝ × ℝ) (z : ℝ × ℝ) =>
        ({p : (ℝ × ℝ) × (ℝ × ℝ) | p.2 + p.1 ∈ O}).indicator
          (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (h, z)) :=
      measurable_one.indicator (hO.measurableSet.preimage (measurable_snd.add measurable_fst))
    have e1 : ∀ h : ℝ × ℝ, μ {z | z + h ∈ O} = ∫⁻ z,
        ({p : (ℝ × ℝ) × (ℝ × ℝ) | p.2 + p.1 ∈ O}).indicator
          (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (h, z) ∂μ := by
      intro h
      rw [← lintegral_indicator_one (hpre h)]
      refine lintegral_congr fun z => ?_
      by_cases hz : z + h ∈ O <;> simp [indicator, hz]
    simp_rw [e1]
    rw [lintegral_lintegral_swap hmeas.aemeasurable]
    calc ∫⁻ z, (∫⁻ h in Q,
          ({p : (ℝ × ℝ) × (ℝ × ℝ) | p.2 + p.1 ∈ O}).indicator
            (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (h, z)) ∂μ
        ≤ ∫⁻ _z, volume O ∂μ := by
          refine lintegral_mono fun z => ?_
          have hz : MeasurableSet {h : ℝ × ℝ | z + h ∈ O} :=
            hO.measurableSet.preimage (measurable_const_add z)
          have : (fun h => ({p : (ℝ × ℝ) × (ℝ × ℝ) | p.2 + p.1 ∈ O}).indicator
              (1 : (ℝ × ℝ) × (ℝ × ℝ) → ℝ≥0∞) (h, z)) = {h : ℝ × ℝ | z + h ∈ O}.indicator 1 := by
            ext h; by_cases hh : z + h ∈ O <;> simp [indicator, hh]
          rw [this, lintegral_indicator_one hz]
          calc (volume.restrict Q) {h : ℝ × ℝ | z + h ∈ O}
              ≤ volume {h : ℝ × ℝ | z + h ∈ O} := Measure.restrict_apply_le _ _
            _ = volume O := by
              rw [Measure.volume_eq_prod]; exact measure_preimage_add _ z O
      _ = μ univ * volume O := by rw [lintegral_const, mul_comm]
      _ ≤ volume O := by
          calc μ univ * volume O ≤ 1 * volume O := by gcongr
            _ = volume O := one_mul _
  have hQv : volume Q = ENNReal.ofReal d * ENNReal.ofReal d := by
    rw [hQ, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc, sub_zero]
  calc ENNReal.ofReal (m / 4 * d ^ 2)
      = ENNReal.ofReal (m / 4) * volume Q := by
        rw [hQv, ← ENNReal.ofReal_mul hd0.le, ← ENNReal.ofReal_mul (by positivity), pow_two]
    _ = ∫⁻ _h in Q, ENNReal.ofReal (m / 4) := by rw [setLIntegral_const]
    _ ≤ ∫⁻ h in Q, μ {z | z + h ∈ O} :=
        setLIntegral_mono' (measurableSet_Icc.prod measurableSet_Icc) hslice
    _ ≤ volume O := hfub

/-- Uniform slice outer measures on a set of first coordinates give product
outer measure; neither the set nor the slices need be measurable. -/
theorem mul_volume_le_prod_of_slices {S : Set (ℝ × (ℝ × ℝ))} {G : Set ℝ} {κ : ℝ≥0∞}
    (hS : ∀ t ∈ G, κ ≤ (volume.prod volume) (Prod.mk t ⁻¹' S)) :
    κ * volume G ≤ (volume.prod (volume.prod volume)) S := by
  set S' := toMeasurable (volume.prod (volume.prod volume)) S
  have hS' : MeasurableSet S' := measurableSet_toMeasurable _ _
  rw [← measure_toMeasurable S, Measure.prod_apply hS']
  have hf : Measurable fun t : ℝ => (volume.prod volume) (Prod.mk t ⁻¹' S') :=
    measurable_measure_prodMk_left hS'
  have hG : G ⊆ {t | κ ≤ (volume.prod volume) (Prod.mk t ⁻¹' S')} := fun t ht =>
    (hS t ht).trans (measure_mono (preimage_mono (subset_toMeasurable _ _)))
  calc κ * volume G ≤ κ * volume {t | κ ≤ (volume.prod volume) (Prod.mk t ⁻¹' S')} := by
        gcongr
    _ ≤ _ := mul_meas_ge_le_lintegral hf κ

end RicciFlow.Analysis.Integral
