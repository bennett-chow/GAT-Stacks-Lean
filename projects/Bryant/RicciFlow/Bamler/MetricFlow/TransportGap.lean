/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MeanDistanceGap
import RicciFlow.MeasureTheory.WassersteinOne.LowerSemicontinuity
/-! # Backward transport gaps: journal Lemma 4.2
The pointwise bounds need no moment assumption. The middle integral bound needs
finite terminal first moment, and the variance-gap upper bound needs finite
terminal variance. The final theorem records the source's full integral chain.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology
universe u
namespace Bamler.MetricFlow
variable {I : Set ℝ}

/-- Loss of primal Wasserstein distance under backward heat evolution. -/
noncomputable def kernelTransportGap (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    (p : F.Slice t × F.Slice t) : ℝ :=
  dist p.1 p.2 -
    (wassersteinOnePrimal (F.kernelProbability s t hst p.1)
      (F.kernelProbability s t hst p.2)).toReal
/-- Backward kernels contract distance, so the transport gap is nonnegative. -/
theorem kernelTransportGap_nonneg (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    (p : F.Slice t × F.Slice t) : 0 ≤ F.kernelTransportGap s t hst p := by
  have h := ENNReal.toReal_mono (edist_ne_top p.1 p.2)
    (F.wassersteinOnePrimal_kernel_le_edist s t hst p.1 p.2)
  rw [edist_dist, ENNReal.toReal_ofReal dist_nonneg] at h
  exact sub_nonneg.mpr h
/-- The transport gap is bounded by terminal distance. -/
theorem kernelTransportGap_le_dist (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    (p : F.Slice t × F.Slice t) : F.kernelTransportGap s t hst p ≤ dist p.1 p.2 :=
  sub_le_self _ ENNReal.toReal_nonneg
/-- The transport gap is Borel measurable, using weak continuity and
transport lower semicontinuity. -/
theorem measurable_kernelTransportGap (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t) :
    Measurable (F.kernelTransportGap s t hst) := by
  have hc : Continuous (fun p : F.Slice t × F.Slice t =>
      (F.kernelProbability s t hst p.1, F.kernelProbability s t hst p.2)) :=
    ((F.continuous_kernelProbability s t hst).comp continuous_fst).prodMk
      ((F.continuous_kernelProbability s t hst).comp continuous_snd)
  have hm := (lowerSemicontinuous_wassersteinOnePrimal.comp hc).measurable
  exact measurable_dist.sub hm.ennreal_toReal
/-- The pointwise upper transport-gap bound of journal Lemma 4.2. -/
theorem kernelTransportGap_le_dist_sub_mean (F : MetricFlow.{u} I) {H : ℝ≥0}
    (hF : F.IsHConcentrated H) (s t : I) (hst : s ≤ t) (p : F.Slice t × F.Slice t) :
    F.kernelTransportGap s t hst p ≤ dist p.1 p.2 -
      (metricMeanDistance (F.kernel s t hst p.1) (F.kernel s t hst p.2)).toReal +
      Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) := by
  have hW : wassersteinOnePrimal (F.kernelProbability s t hst p.1)
      (F.kernelProbability s t hst p.2) ≠ ∞ :=
    ne_top_of_le_ne_top (edist_ne_top p.1 p.2)
      (F.wassersteinOnePrimal_kernel_le_edist s t hst p.1 p.2)
  have hC : 0 ≤ (H : ℝ) * ((t : ℝ) - s) := mul_nonneg H.coe_nonneg (sub_nonneg.mpr hst)
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨hW, by finiteness⟩)
      (F.metricMeanDistance_kernel_le_transport_add hF s t hst p.1 p.2)
  rw [ENNReal.toReal_add hW (by finiteness), ← ENNReal.toReal_rpow,
    ENNReal.toReal_ofReal hC, ← Real.sqrt_eq_rpow] at h
  dsimp [kernelTransportGap]
  linarith
/-- Finite terminal mean distance makes the transport gap integrable. -/
theorem integrable_kernelTransportGap (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    (μ ν : ProbabilityMeasure (F.Slice t))
    (hfin : metricMeanDistance (μ : Measure (F.Slice t)) ν ≠ ∞) :
    Integrable (F.kernelTransportGap s t hst)
      ((μ : Measure (F.Slice t)).prod (ν : Measure (F.Slice t))) := by
  have hdist := (integrable_dist_prod_iff_metricMeanDistance_ne_top
    (μ : Measure (F.Slice t)) ν).mpr hfin
  exact hdist.mono' (F.measurable_kernelTransportGap s t hst).aestronglyMeasurable
    (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (F.kernelTransportGap_nonneg s t hst p)]
      exact F.kernelTransportGap_le_dist s t hst p)

theorem ConjugateHeatFlow.integral_kernelTransportGap_sub_le
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (hfin : metricMeanDistance (μ.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞) :
    (∫ x, ∫ y, F.kernelTransportGap s t hst (x, y)
      ∂(ν.probability t : Measure (F.Slice t)) ∂(μ.probability t : Measure (F.Slice t))) -
      Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) ≤
        (metricMeanDistance (μ.probability t : Measure (F.Slice t))
          (ν.probability t)).toReal -
        (metricMeanDistance (μ.probability s : Measure (F.Slice s))
          (ν.probability s)).toReal := by
  let R := (μ.probability t : Measure (F.Slice t)).prod
    (ν.probability t : Measure (F.Slice t))
  let m (p : F.Slice t × F.Slice t) :=
    metricMeanDistance (F.kernel s t hst p.1) (F.kernel s t hst p.2)
  have hm : Measurable m := measurable_metricMeanDistance_kernel _ _
  have hM : (∫⁻ p, m p ∂R) =
      metricMeanDistance (μ.probability s : Measure (F.Slice s)) (ν.probability s) := by
    rw [μ.reproduction s t hst, ν.reproduction s t hst, metricMeanDistance_comp_kernel]
    exact lintegral_prod _ hm.aemeasurable
  have hms : metricMeanDistance (μ.probability s : Measure (F.Slice s))
      (ν.probability s) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, by finiteness⟩)
      (μ.metricMeanDistance_le_add F hF ν s t hst)
  have hmi : Integrable (fun p => (m p).toReal) R :=
    integrable_toReal_of_lintegral_ne_top hm.aemeasurable (by rw [hM]; exact hms)
  have hmr : (∫ p, (m p).toReal ∂R) =
      (metricMeanDistance (μ.probability s : Measure (F.Slice s))
        (ν.probability s)).toReal := by
    rw [integral_toReal hm.aemeasurable (ae_lt_top hm (by rw [hM]; exact hms)), hM]
  have hdi : Integrable (fun p : F.Slice t × F.Slice t => dist p.1 p.2) R :=
    (integrable_dist_prod_iff_metricMeanDistance_ne_top _ _).mpr hfin
  have hgi := F.integrable_kernelTransportGap s t hst (μ.probability t) (ν.probability t) hfin
  have hb := integral_mono
    (f := fun p => F.kernelTransportGap s t hst p + (m p).toReal)
    (g := fun p => dist p.1 p.2 + Real.sqrt ((H : ℝ) * ((t : ℝ) - s))) (hgi.add hmi)
    (hdi.add (integrable_const (Real.sqrt ((H : ℝ) * ((t : ℝ) - s))))) (fun p => ?_)
  · rw [integral_add hgi hmi, integral_add hdi (integrable_const _), hmr] at hb
    simp only [integral_const, Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hb
    rw [← metricMeanDistance_toReal_eq_integral_prod] at hb
    rw [integral_prod _ hgi] at hb
    linarith
  · have h := F.kernelTransportGap_le_dist_sub_mean hF s t hst p
    change F.kernelTransportGap s t hst p ≤ dist p.1 p.2 - (m p).toReal + _ at h
    linarith

theorem integral_kernelTransportGap_nonneg
    (F : MetricFlow.{u} I) (s t : I) (hst : s ≤ t)
    (μ ν : ProbabilityMeasure (F.Slice t)) :
    0 ≤ ∫ x, ∫ y, F.kernelTransportGap s t hst (x, y)
      ∂(ν : Measure (F.Slice t)) ∂(μ : Measure (F.Slice t)) :=
  integral_nonneg fun x => integral_nonneg fun y => F.kernelTransportGap_nonneg s t hst (x, y)

theorem kernelTransportGap_le_dist_sub_integral
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (s t : I) (hst : s ≤ t) (x y : F.Slice t) :
    F.kernelTransportGap s t hst (x, y) ≤ dist x y -
      (∫ a, ∫ b, dist a b ∂F.kernel s t hst y ∂F.kernel s t hst x) +
      Real.sqrt ((H : ℝ) * ((t : ℝ) - s)) := by
  have hm := metricMeanDistance_ne_top_of_metricVariance_ne_top
    (F.kernel s t hst x) (F.kernel s t hst y) (F.kernel_variance_ne_top hF s t hst x y)
  simpa only [metricMeanDistance_toReal_eq_integral_integral _ _ hm] using
    F.kernelTransportGap_le_dist_sub_mean hF s t hst (x, y)

theorem ConjugateHeatFlow.mean_distance_gap_bounds
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (hfin : metricVariance (μ.probability t : Measure (F.Slice t)) (μ.probability t) ≠ ∞) :
    let C := Real.sqrt ((H : ℝ) * ((t : ℝ) - s));
    let G := ∫ x, ∫ y, F.kernelTransportGap s t hst (x, y)
      ∂(μ.probability t : Measure (F.Slice t)) ∂(μ.probability t : Measure (F.Slice t));
    let D := (∫ x, ∫ y, dist x y
      ∂(μ.probability t : Measure (F.Slice t)) ∂(μ.probability t : Measure (F.Slice t))) -
      (∫ x, ∫ y, dist x y
      ∂(μ.probability s : Measure (F.Slice s)) ∂(μ.probability s : Measure (F.Slice s)));
    -C ≤ G - C ∧ G - C ≤ D ∧
      D ≤ Real.sqrt ((metricVariance (μ.probability t : Measure (F.Slice t))
        (μ.probability t)).toReal -
        (metricVariance (μ.probability s : Measure (F.Slice s)) (μ.probability s)).toReal +
        (H : ℝ) * ((t : ℝ) - s)) + 2 * C := by
  dsimp only
  have hvs : metricVariance (μ.probability s : Measure (F.Slice s)) (μ.probability s) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩)
      (F.variance_le hF μ μ s t hst)
  have hmt := metricMeanDistance_ne_top_of_metricVariance_ne_top
    (μ.probability t : Measure (F.Slice t)) (μ.probability t) hfin
  have hms := metricMeanDistance_ne_top_of_metricVariance_ne_top
    (μ.probability s : Measure (F.Slice s)) (μ.probability s) hvs
  have hl := μ.integral_kernelTransportGap_sub_le F hF μ s t hst hmt
  have hu := μ.metricMeanDistance_sub_le_sqrt_variance_gap F hF μ s t hst hfin
  rw [metricMeanDistance_toReal_eq_integral_integral _ _ hmt,
    metricMeanDistance_toReal_eq_integral_integral _ _ hms] at hl hu
  refine ⟨?_, hl, hu⟩
  linarith [F.integral_kernelTransportGap_nonneg s t hst (μ.probability t) (μ.probability t)]

end Bamler.MetricFlow
