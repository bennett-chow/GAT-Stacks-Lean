/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.MassDistribution
/-! # Uniform mass and variance bounds near a reference time
Each fixed spatial scale has its own eventual positive mass bound. Right-isolated
times are handled separately; no time-interval hypothesis is imposed.
-/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A fixed nearby future time supplies a positive mass bound uniformly
along earlier times approaching the reference time. -/
theorem ConjugateHeatFlow.eventually_massDistribution_pos_of_future_time
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (T : I) {t₀ ε : ℝ} (hT : t₀ < T)
    (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hscale : 8 * ((T : ℝ) - t₀) * (H : ℝ) < ε ^ 3)
    (hfin : metricVariance (μ.probability T : Measure (F.Slice T)) (μ.probability T) ≠ ∞)
    {ι : Type v} (l : Filter ι) (s : ι → I)
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 t₀)) :
    ∃ a : Ioo (0 : ℝ) 1, ∀ᶠ i in l,
      ENNReal.ofReal (a : ℝ) ≤ Bamler.Compactness.massDistribution (μ.probability (s i)) 1 ε := by
  let V : ℝ≥0 := ⟨(metricVariance (μ.probability T : Measure (F.Slice T))
    (μ.probability T)).toReal, ENNReal.toReal_nonneg⟩
  have hV : metricVariance (μ.probability T : Measure (F.Slice T)) (μ.probability T) ≤
      ENNReal.ofReal ((V : ℝ) * (1 : ℝ) ^ 2) := by
    simp only [one_pow, mul_one]
    change _ ≤ ENNReal.ofReal (metricVariance
      (μ.probability T : Measure (F.Slice T)) (μ.probability T)).toReal
    rw [ENNReal.ofReal_toReal hfin]
  let f : ℝ → ℝ := fun t => (1 / 2 : ℝ) *
    gaussianProfile (-Real.sqrt (8 * (V : ℝ) / (ε * ((T : ℝ) - t))))
  have hf : ContinuousAt f t₀ := by
    dsimp [f]
    apply continuousAt_const.mul
    apply continuous_gaussianProfile.continuousAt.comp
    apply ContinuousAt.neg
    apply Real.continuous_sqrt.continuousAt.comp
    exact continuousAt_const.div
      (continuousAt_const.mul (continuousAt_const.sub continuousAt_id))
      (mul_ne_zero hε.ne' (sub_pos.mpr hT).ne')
  have hfpos : 0 < f t₀ := mul_pos (by norm_num) (gaussianProfile_mem_Ioo _).1
  have hfone : f t₀ < 1 := by
    have hp := (gaussianProfile_mem_Ioo
      (-Real.sqrt (8 * (V : ℝ) / (ε * ((T : ℝ) - t₀))))).2
    dsimp [f]
    linarith
  let a : Ioo (0 : ℝ) 1 := ⟨f t₀ / 2, by constructor <;> linarith⟩
  refine ⟨a, ?_⟩
  have hbound : ∀ᶠ i in l, (a : ℝ) < f (s i) :=
    (hf.tendsto.comp hs).eventually (lt_mem_nhds (show (a : ℝ) < f t₀ by
      dsimp [a]; linarith))
  have hbefore : ∀ᶠ i in l, (s i : ℝ) < T := hs.eventually (gt_mem_nhds hT)
  have hscale' : ∀ᶠ i in l, 8 * ((T : ℝ) - s i) * (H : ℝ) < ε ^ 3 :=
    (((tendsto_const_nhds (x := (T : ℝ))).sub hs).const_mul 8 |>.mul_const (H : ℝ)).eventually
      (gt_mem_nhds hscale)
  filter_upwards [hbound, hbefore, hscale'] with i hi hTi hscalei
  have h := μ.massDistribution_ge_gaussian F hF (s i) T (sub_pos.mpr hTi)
    hε hε1 zero_lt_one (by simp) hscalei.le hV
  have hlow : ENNReal.ofReal (f (s i)) ≤
      Bamler.Compactness.massDistribution (μ.probability (s i)) 1 ε := by
    simpa only [f, ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
      ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
      ENNReal.ofReal_one, ENNReal.ofReal_ofNat] using h
  exact (ENNReal.ofReal_le_ofReal hi.le).trans hlow
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- At a right accumulation time, every fixed spatial scale has an eventual
positive mass-distribution bound along any convergent family of slice times. -/
theorem ConjugateHeatFlow.eventually_massDistribution_pos_of_right_accumulation
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) {t₀ ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hacc : ∀ δ : ℝ, 0 < δ → ∃ T : I, t₀ < T ∧ (T : ℝ) < t₀ + δ)
    (hfin : ∀ T, metricVariance (μ.probability T : Measure (F.Slice T))
      (μ.probability T) ≠ ∞)
    {ι : Type v} (l : Filter ι) (s : ι → I)
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 t₀)) :
    ∃ a : Ioo (0 : ℝ) 1, ∀ᶠ i in l,
      ENNReal.ofReal (a : ℝ) ≤ Bamler.Compactness.massDistribution (μ.probability (s i)) 1 ε := by
  have hsmall : ∀ᶠ τ in 𝓝 (0 : ℝ), 8 * τ * (H : ℝ) < ε ^ 3 := by
    have hc : Continuous (fun τ : ℝ => 8 * τ * (H : ℝ)) := by fun_prop
    apply hc.continuousAt.eventually_lt_const
    simpa using pow_pos hε 3
  obtain ⟨δ, hδ, hδsmall⟩ := Metric.mem_nhds_iff.mp hsmall
  obtain ⟨T, hT, hTδ⟩ := hacc δ hδ
  apply μ.eventually_massDistribution_pos_of_future_time F hF T hT hε hε1
    _ (hfin T) l s hs
  apply hδsmall
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos (sub_pos.mpr hT)]
  linarith

/-- Approaching from the closed future, every fixed spatial scale has an
eventual positive mass bound, including right-isolated reference times. -/
theorem ConjugateHeatFlow.eventually_massDistribution_pos_of_tendsto_from_future
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I) {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hfin : ∀ T, metricVariance (μ.probability T : Measure (F.Slice T))
      (μ.probability T) ≠ ∞)
    {ι : Type v} (l : Filter ι) (s : ι → I)
    (hs : Tendsto (fun i => (s i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (hge : ∀ᶠ i in l, t₀ ≤ s i) :
    ∃ a : Ioo (0 : ℝ) 1, ∀ᶠ i in l,
      ENNReal.ofReal (a : ℝ) ≤ Bamler.Compactness.massDistribution (μ.probability (s i)) 1 ε := by
  by_cases hacc : ∀ δ : ℝ, 0 < δ → ∃ T : I, (t₀ : ℝ) < T ∧ (T : ℝ) < t₀ + δ
  · exact μ.eventually_massDistribution_pos_of_right_accumulation
      F hF hε hε1 hacc hfin l s hs
  · push Not at hacc
    obtain ⟨δ, hδ, hδiso⟩ := hacc
    have heq : ∀ᶠ i in l, s i = t₀ := by
      have hnear : ∀ᶠ i in l, (s i : ℝ) < (t₀ : ℝ) + δ :=
        hs.eventually (gt_mem_nhds (by linarith))
      filter_upwards [hge, hnear] with i hi hnear
      exact le_antisymm (le_of_not_gt fun hgt => not_le_of_gt hnear (hδiso (s i) hgt)) hi
    have hpos := Bamler.Compactness.massDistribution_pos (μ.probability t₀)
      (r := 1) (by norm_num) hε
    have hfinite := Bamler.Compactness.massDistribution_le_one (μ.probability t₀) 1 ε
    let b := (Bamler.Compactness.massDistribution (μ.probability t₀) 1 ε).toReal
    have hb : 0 < b := ENNReal.toReal_pos hpos.ne' (ne_top_of_le_ne_top (by norm_num) hfinite)
    have hb1 : b ≤ 1 := by
      simpa [b] using ENNReal.toReal_mono (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hfinite
    let a : Ioo (0 : ℝ) 1 := ⟨b / 2, by constructor <;> linarith⟩
    refine ⟨a, heq.mono fun i hi => ?_⟩
    rw [hi]
    apply (ENNReal.ofReal_le_iff_le_toReal (ne_top_of_le_ne_top (by norm_num) hfinite)).mpr
    change b / 2 ≤ b
    linarith
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Finite-variance conjugate flows have a uniform variance bound along times
converging from the closed future of a time in their domain. -/
theorem ConjugateHeatFlow.eventually_variance_le_of_tendsto_from_future
    (F : MetricFlow.{u} I) {H : ℝ≥0} (hF : F.IsHConcentrated H)
    (μ : F.ConjugateHeatFlow) (t₀ : I)
    (hfin : ∀ T, metricVariance (μ.probability T : Measure (F.Slice T))
      (μ.probability T) ≠ ∞)
    {ι : Type v} (l : Filter ι) (t : ι → I)
    (ht : Tendsto (fun i => (t i : ℝ)) l (𝓝 (t₀ : ℝ)))
    (hge : ∀ᶠ i in l, t₀ ≤ t i) :
    ∃ V : ℝ≥0, ∀ᶠ i in l,
      metricVariance (μ.probability (t i) : Measure (F.Slice (t i)))
        (μ.probability (t i)) ≤ (V : ℝ≥0∞) := by
  by_cases hfut : ∃ T : I, t₀ < T
  · obtain ⟨T, hT⟩ := hfut
    let A := metricVariance (μ.probability T : Measure (F.Slice T)) (μ.probability T) +
      ENNReal.ofReal ((H : ℝ) * ((T : ℝ) - t₀ + 1))
    have hA : A ≠ ∞ := ENNReal.add_ne_top.mpr ⟨hfin T, ENNReal.ofReal_ne_top⟩
    refine ⟨A.toNNReal, ?_⟩
    have hbefore : ∀ᶠ i in l, (t i : ℝ) < T := ht.eventually (gt_mem_nhds hT)
    have hafter : ∀ᶠ i in l, (t₀ : ℝ) - 1 < t i :=
      ht.eventually (lt_mem_nhds (by linarith))
    filter_upwards [hbefore, hafter] with i hi hlo
    rw [ENNReal.coe_toNNReal hA]
    refine (F.variance_le hF μ μ (t i) T hi.le).trans (add_le_add le_rfl ?_)
    apply ENNReal.ofReal_le_ofReal
    exact mul_le_mul_of_nonneg_left (by linarith) H.coe_nonneg
  · have htop : ∀ T : I, T ≤ t₀ := fun T => le_of_not_gt (fun h => hfut ⟨T, h⟩)
    let A := metricVariance (μ.probability t₀ : Measure (F.Slice t₀)) (μ.probability t₀)
    refine ⟨A.toNNReal, hge.mono fun i hi => ?_⟩
    have heq : t i = t₀ := le_antisymm (htop _) hi
    rw [heq, ENNReal.coe_toNNReal (hfin t₀)]
end Bamler.MetricFlow
