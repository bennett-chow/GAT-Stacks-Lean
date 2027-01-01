/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.TransportGap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
/-! # Pointwise kernel gaps and terminal mean convergence
The averaged gap bounds the loss of independent mean distance. Dominated
convergence on the fixed terminal slice gives convergence for conjugate pairs.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The loss of independent mean distance is bounded above by the averaged
kernel transport gap. This complements the other side of Lemma 4.2. -/
theorem ConjugateHeatFlow.mean_sub_le_integral_kernelTransportGap
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow) (s t : I) (hst : s ≤ t)
    (hfin : metricMeanDistance (μ.probability t : Measure (F.Slice t))
      (ν.probability t) ≠ ∞) :
    (metricMeanDistance (μ.probability t : Measure (F.Slice t))
      (ν.probability t)).toReal -
    (metricMeanDistance (μ.probability s : Measure (F.Slice s))
      (ν.probability s)).toReal ≤
    ∫ p, F.kernelTransportGap s t hst p
      ∂(μ.probability t : Measure (F.Slice t)).prod (ν.probability t) := by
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
  have hb := integral_mono (f := fun p => dist p.1 p.2 - (m p).toReal)
    (g := F.kernelTransportGap s t hst) (hdi.sub hmi) hgi (fun p => ?_)
  · rw [integral_sub hdi hmi, hmr, ← metricMeanDistance_toReal_eq_integral_prod] at hb
    exact hb
  · have hmk := metricMeanDistance_ne_top_of_metricVariance_ne_top
      (F.kernel s t hst p.1) (F.kernel s t hst p.2)
      (F.kernel_variance_ne_top hF s t hst p.1 p.2)
    have hW := ENNReal.toReal_mono hmk (wassersteinOnePrimal_le_metricMeanDistance
      (F.kernelProbability s t hst p.1) (F.kernelProbability s t hst p.2))
    change dist p.1 p.2 - (m p).toReal ≤ dist p.1 p.2 - _
    exact sub_le_sub_left hW _
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Pointwise vanishing kernel gaps give mean convergence for every finite-moment
conjugate pair, by dominated convergence on the fixed terminal slice. -/
theorem ConjugateHeatFlow.tendsto_mean_of_tendsto_kernelTransportGap
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ ν : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
      (ν.probability t₀) ≠ ∞)
    {ι : Type v} (l : Filter ι) [l.IsCountablyGenerated]
    (s : ι → I) (hs₀ : ∀ i, s i ≤ t₀)
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (hgap : ∀ p : F.Slice t₀ × F.Slice t₀,
      Tendsto (fun i => F.kernelTransportGap (s i) t₀ (hs₀ i) p) l (𝓝 0)) :
    Tendsto (fun i => (metricMeanDistance
      (μ.probability (s i) : Measure (F.Slice (s i))) (ν.probability (s i))).toReal)
      l (𝓝 (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
        (ν.probability t₀)).toReal) := by
  let R := (μ.probability t₀ : Measure (F.Slice t₀)).prod
    (ν.probability t₀ : Measure (F.Slice t₀))
  let G : ι → ℝ := fun i => ∫ p, F.kernelTransportGap (s i) t₀ (hs₀ i) p ∂R
  have hG : Tendsto G l (𝓝 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (μ := R) (F := fun i => F.kernelTransportGap (s i) t₀ (hs₀ i))
      (f := fun _ => (0 : ℝ)) (fun p : F.Slice t₀ × F.Slice t₀ => dist p.1 p.2)
      (Eventually.of_forall fun i =>
        (F.measurable_kernelTransportGap (s i) t₀ (hs₀ i)).aestronglyMeasurable)
      (Eventually.of_forall fun i => Eventually.of_forall fun p => by
        rw [Real.norm_of_nonneg (F.kernelTransportGap_nonneg (s i) t₀ (hs₀ i) p)]
        exact F.kernelTransportGap_le_dist (s i) t₀ (hs₀ i) p)
      ((integrable_dist_prod_iff_metricMeanDistance_ne_top _ _).mpr hfin)
      (Eventually.of_forall hgap)
    simpa only [integral_zero] using h
  let C : ι → ℝ := fun i => Real.sqrt ((H : ℝ) * ((t₀ : ℝ) - s i))
  have hC : Tendsto C l (𝓝 0) := by
    have h := ((tendsto_const_nhds (x := (H : ℝ))).mul
      ((tendsto_const_nhds (x := (t₀ : ℝ))).sub hs)).sqrt
    simpa only [sub_self, mul_zero, Real.sqrt_zero] using h
  let D : ι → ℝ := fun i =>
    (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀)) (ν.probability t₀)).toReal -
    (metricMeanDistance (μ.probability (s i) : Measure (F.Slice (s i)))
      (ν.probability (s i))).toReal
  have hlow : ∀ i, G i - C i ≤ D i := by
    intro i
    have h := μ.integral_kernelTransportGap_sub_le F hF ν (s i) t₀ (hs₀ i) hfin
    rw [← integral_prod _ (F.integrable_kernelTransportGap (s i) t₀ (hs₀ i)
      (μ.probability t₀) (ν.probability t₀) hfin)] at h
    exact h
  have hupp : ∀ i, D i ≤ G i := fun i =>
    μ.mean_sub_le_integral_kernelTransportGap F hF ν (s i) t₀ (hs₀ i) hfin
  have hD : Tendsto D l (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (by simpa only [sub_zero] using hG.sub hC) hG hlow hupp
  have hh := (tendsto_const_nhds (x :=
    (metricMeanDistance (μ.probability t₀ : Measure (F.Slice t₀))
      (ν.probability t₀)).toReal)).sub hD
  simpa only [D, sub_sub_cancel, sub_zero] using hh
end Bamler.MetricFlow
