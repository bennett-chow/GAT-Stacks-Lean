/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.GaussianEvent
import RicciFlow.Bamler.MetricFlow.Centers
import RicciFlow.Bamler.Compactness.MassDistribution
import RicciFlow.MeasureTheory.Integral.GoodSetTail
/-! # Mass distribution from a later controlled slice: journal Proposition 4.1 -/
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory Set Filter TopologicalSpace
  Bamler
open scoped ENNReal NNReal Topology
universe u v
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- A terminal ball of large mass and concentration of backward kernels yield the explicit
Gaussian mass-distribution bound on the earlier slice. -/
theorem ConjugateHeatFlow.massDistribution_ge_of_terminal_ball (F : MetricFlow I)
    {H : ℝ≥0} (hF : F.IsHConcentrated H) (μ : F.ConjugateHeatFlow)
    (s t : I) (hst : s < t) (p : F.Slice t) {D ε r : ℝ}
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 < r)
    (hmass : (μ.probability t : Measure (F.Slice t)) (Metric.ball p D)ᶜ ≤
      ENNReal.ofReal (ε / 2))
    (hC : ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ≤
      ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε * r / 2) ^ 2) :
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal
        (gaussianProfile (-(2 * D) / Real.sqrt ((t : ℝ) - s))) ≤
      Bamler.Compactness.massDistribution (μ.probability s) r ε := by
  let R := ε * r / 2
  have hR : 0 < R := by dsimp [R]; positivity
  let B := Metric.ball p D
  let Z : Set (F.Slice s) :=
    {z | ∃ x ∈ B, F.IsHCenter H s t hst.le x z}
  let W := Metric.thickening R Z
  let c := ENNReal.ofReal (gaussianProfile (-(2 * D) / Real.sqrt ((t : ℝ) - s)))
  have hB : MeasurableSet B := Metric.isOpen_ball.measurableSet
  have hW : MeasurableSet W := Metric.isOpen_thickening.measurableSet
  have hqhalf : ENNReal.ofReal (ε / 2) ≤ (1 / 2 : ℝ≥0∞) := by
    simpa using ENNReal.ofReal_le_ofReal (by linarith : ε / 2 ≤ 1 / 2)
  have hhalf : (1 / 2 : ℝ≥0∞) ≤ (μ.probability t : Measure (F.Slice t)) B :=
    half_le_measure_of_compl_le_half _ hB
      (hmass.trans hqhalf)
  have hcenter {x : F.Slice t} {z : F.Slice s}
      (hz : F.IsHCenter H s t hst.le x z) :
      F.kernel s t hst.le x (Metric.ball z R)ᶜ ≤ ENNReal.ofReal (ε / 2) := by
    refine (measure_compl_ball_le_metricVariance_div _ z hR).trans ?_
    exact (ENNReal.div_le_div_right (hz.trans hC) _).trans_eq
      (ENNReal.mul_div_cancel_right
        (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hR).ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have hWball (w : F.Slice s) (hw : w ∈ W) :
      (1 / 2 : ℝ≥0∞) * c ≤
        (μ.probability s : Measure (F.Slice s)) (Metric.closedBall w (ε * r)) := by
    obtain ⟨z, ⟨x, hx, hz⟩, hwz⟩ := Metric.mem_thickening_iff.mp hw
    have hsub : Metric.ball z R ⊆ Metric.closedBall w (ε * r) := by
      intro v hv
      have hvz : dist v z < R := hv
      have htri := dist_triangle v z w
      rw [dist_comm z w] at htri
      apply Metric.mem_closedBall.mpr
      dsimp [R] at hvz hwz
      linarith
    have hxhalf : (1 / 2 : ℝ≥0∞) ≤
        F.kernel s t hst.le x (Metric.closedBall w (ε * r)) :=
      (half_le_measure_of_compl_le_half _ Metric.isOpen_ball.measurableSet
        ((hcenter hz).trans hqhalf)).trans (measure_mono hsub)
    have hrow (y : F.Slice t) (hy : y ∈ B) :
        c ≤ F.kernel s t hst.le y (Metric.closedBall w (ε * r)) := by
      apply F.gaussianProfile_neg_diameter_le_kernel s t hst
        Metric.isClosed_closedBall.measurableSet x y _ hxhalf
      have hxp : dist x p < D := hx
      have hyp : dist y p < D := hy
      have htri := dist_triangle x p y
      rw [dist_comm p y] at htri
      linarith
    calc
      _ ≤ c * (μ.probability t : Measure (F.Slice t)) B := by
        rw [mul_comm]
        exact mul_le_mul le_rfl hhalf bot_le bot_le
      _ = ∫⁻ y, B.indicator (fun _ => c) y ∂(μ.probability t : Measure (F.Slice t)) := by
        rw [lintegral_indicator hB, setLIntegral_const]
      _ ≤ ∫⁻ y, F.kernel s t hst.le y (Metric.closedBall w (ε * r))
          ∂(μ.probability t : Measure (F.Slice t)) := by
        apply lintegral_mono
        intro y
        by_cases hy : y ∈ B
        · simpa [hy] using hrow y hy
        · simp [hy]
      _ = _ := by
        rw [μ.reproduction s t hst.le, Measure.bind_apply
          Metric.isClosed_closedBall.measurableSet (F.kernel s t hst.le).aemeasurable]
  have hbad : (μ.probability s : Measure (F.Slice s)) Wᶜ ≤ ENNReal.ofReal ε := by
    rw [μ.reproduction s t hst.le, Measure.bind_apply hW.compl
      (F.kernel s t hst.le).aemeasurable]
    have hgood (x : F.Slice t) (hx : x ∈ B) :
        F.kernel s t hst.le x Wᶜ ≤ ENNReal.ofReal (ε / 2) := by
      obtain ⟨z, hz⟩ := F.exists_isHCenter hF s t hst.le x
      have hzZ : z ∈ Z := ⟨x, hx, hz⟩
      exact (measure_mono (compl_subset_compl.mpr
        (Metric.ball_subset_thickening hzZ R))).trans (hcenter hz)
    have hb := lintegral_le_const_add_mul_setLIntegral (μ.probability t : Measure (F.Slice t))
      hB (fun x => F.kernel s t hst.le x Wᶜ) (fun _ => 1) measurable_const
      (k := 1) hgood (fun x => prob_le_one.trans (by simp))
    simp only [setLIntegral_const, one_mul] at hb
    refine hb.trans ((add_le_add le_rfl hmass).trans_eq ?_)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  apply (Bamler.Compactness.le_massDistribution_iff _ _ _ ?_).mpr
  · exact (measure_mono (show {x |
        (μ.probability s : Measure (F.Slice s)) (Metric.closedBall x (ε * r)) <
          (1 / 2 : ℝ≥0∞) * c} ⊆ Wᶜ from
      fun x hx hxW => not_lt_of_ge (hWball x hxW) hx)).trans hbad
  · have hc : c ≤ 1 := by
      simpa [c] using ENNReal.ofReal_le_ofReal (gaussianProfile_mem_Ioo
        (-(2 * D) / Real.sqrt ((t : ℝ) - s))).2.le
    exact (mul_le_mul le_rfl hc bot_le bot_le).trans (by norm_num)
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The quantitative source estimate when the terminal variance bound is positive. -/
theorem ConjugateHeatFlow.massDistribution_ge_gaussian_of_pos_variance_bound
    (F : MetricFlow I) {H V : ℝ≥0} (hF : F.IsHConcentrated H)
    (hVpos : 0 < V) (μ : F.ConjugateHeatFlow)
    (s t : I) {τ ε r : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 < r)
    (htime : (t : ℝ) - s = τ * r ^ 2)
    (hscale : 8 * τ * (H : ℝ) ≤ ε ^ 3)
    (hV : metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (gaussianProfile (-Real.sqrt (8 * V / (ε * τ)))) ≤
      Bamler.Compactness.massDistribution (μ.probability s) r ε := by
  have hst : s < t := by
    change (s : ℝ) < t
    have hp : 0 < τ * r ^ 2 := mul_pos hτ (sq_pos_of_pos hr)
    linarith
  obtain ⟨p, hp⟩ := exists_metricVariance_dirac_le
    (μ.probability t : Measure (F.Slice t))
  let D := Real.sqrt (2 * (V : ℝ) / ε) * r
  have hVr : 0 < (V : ℝ) := hVpos
  have hD : 0 < D := mul_pos (Real.sqrt_pos.mpr (by positivity)) hr
  have hDsq : D ^ 2 = (2 * (V : ℝ) / ε) * r ^ 2 := by
    dsimp [D]
    rw [mul_pow, Real.sq_sqrt (by positivity)]
  have hcenter : metricVariance (Measure.dirac p) (μ.probability t) ≤
      ENNReal.ofReal (ε / 2) * ENNReal.ofReal D ^ 2 := by
    refine (hp.trans hV).trans_eq ?_
    rw [← ENNReal.ofReal_pow hD.le, ← ENNReal.ofReal_mul (by positivity), hDsq]
    congr 1
    field_simp
  have hmass : (μ.probability t : Measure (F.Slice t)) (Metric.ball p D)ᶜ ≤
      ENNReal.ofReal (ε / 2) := by
    refine (measure_compl_ball_le_metricVariance_div _ p hD).trans ?_
    exact (ENNReal.div_le_div_right hcenter _).trans_eq
      (ENNReal.mul_div_cancel_right
        (pow_ne_zero 2 (ENNReal.ofReal_pos.mpr hD).ne')
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top))
  have hC : ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ≤
      ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε * r / 2) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [htime]
    nlinarith [mul_le_mul_of_nonneg_right hscale (sq_nonneg r)]
  have harg : (2 * D) ^ 2 / ((t : ℝ) - s) = 8 * (V : ℝ) / (ε * τ) := by
    rw [htime, mul_pow, hDsq]
    field_simp
    ring
  have hroot : 2 * D / Real.sqrt ((t : ℝ) - s) =
      Real.sqrt (8 * (V : ℝ) / (ε * τ)) := by
    calc
      _ = Real.sqrt ((2 * D) ^ 2 / ((t : ℝ) - s)) := by
        rw [Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (by positivity)]
      _ = _ := by rw [harg]
  have h := μ.massDistribution_ge_of_terminal_ball F hF s t hst p hε hε1 hr hmass hC
  simpa only [neg_div, hroot] using h
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Journal Proposition 4.1 with the equivalent cubic scale condition, including zero variance.
Only the variance at the chosen later time is needed. -/
theorem ConjugateHeatFlow.massDistribution_ge_gaussian
    (F : MetricFlow I) {H V : ℝ≥0} (hF : F.IsHConcentrated H) (μ : F.ConjugateHeatFlow)
    (s t : I) {τ ε r : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 < r)
    (htime : (t : ℝ) - s = τ * r ^ 2)
    (hscale : 8 * τ * (H : ℝ) ≤ ε ^ 3)
    (hV : metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (gaussianProfile (-Real.sqrt (8 * V / (ε * τ)))) ≤
      Bamler.Compactness.massDistribution (μ.probability s) r ε := by
  rcases eq_or_lt_of_le (show (0 : ℝ≥0) ≤ V from zero_le) with hzero | hpos
  · subst V
    have hst : s < t := by
      change (s : ℝ) < t
      have hp : 0 < τ * r ^ 2 := mul_pos hτ (sq_pos_of_pos hr)
      linarith
    obtain ⟨p, hp⟩ := exists_metricVariance_dirac_le
      (μ.probability t : Measure (F.Slice t))
    have hvzero : metricVariance (Measure.dirac p) (μ.probability t) = 0 :=
      le_antisymm (hp.trans (by simpa using hV)) bot_le
    have hdirac := (metricVariance_dirac_eq_zero_iff _ p).mp hvzero
    have hC : ENNReal.ofReal ((H : ℝ) * ((t : ℝ) - s)) ≤
        ENNReal.ofReal (ε / 2) * ENNReal.ofReal (ε * r / 2) ^ 2 := by
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      rw [htime]
      nlinarith [mul_le_mul_of_nonneg_right hscale (sq_nonneg r)]
    let f : ℝ → ℝ≥0∞ := fun D => (1 / 2 : ℝ≥0∞) * ENNReal.ofReal
      (gaussianProfile (-(2 * D) / Real.sqrt ((t : ℝ) - s)))
    have hf : Continuous f :=
      (ENNReal.continuous_const_mul (by norm_num)).comp
        (ENNReal.continuous_ofReal.comp (continuous_gaussianProfile.comp
          ((continuous_const.mul continuous_id).neg.div_const _)))
    have hlim : Tendsto f (𝓝[>] (0 : ℝ)) (𝓝 (f 0)) :=
      (hf.tendsto 0).mono_left inf_le_left
    have hle : f 0 ≤ Bamler.Compactness.massDistribution (μ.probability s) r ε := by
      apply le_of_tendsto hlim
      filter_upwards [self_mem_nhdsWithin] with D hD
      apply μ.massDistribution_ge_of_terminal_ball F hF s t hst p hε hε1 hr _ hC
      rw [hdirac]
      simp [Metric.mem_ball_self hD]
    simpa [f] using hle
  · exact μ.massDistribution_ge_gaussian_of_pos_variance_bound F hF hpos
      s t hτ hε hε1 hr htime hscale hV
end Bamler.MetricFlow

namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- The precise cube-root scale condition from journal Proposition 4.1. -/
theorem ConjugateHeatFlow.massDistribution_ge_gaussian_of_cuberoot
    (F : MetricFlow I) {H V : ℝ≥0} (hF : F.IsHConcentrated H) (μ : F.ConjugateHeatFlow)
    (s t : I) {τ ε r : ℝ} (hτ : 0 < τ) (hε : 0 < ε) (hε1 : ε ≤ 1) (hr : 0 < r)
    (htime : (t : ℝ) - s = τ * r ^ 2)
    (hscale : 2 * (τ * (H : ℝ)) ^ (1 / (3 : ℝ)) ≤ ε)
    (hV : metricVariance (μ.probability t : Measure (F.Slice t))
      (μ.probability t) ≤ ENNReal.ofReal ((V : ℝ) * r ^ 2)) :
    (1 / 2 : ℝ≥0∞) * ENNReal.ofReal (gaussianProfile (-Real.sqrt (8 * V / (ε * τ)))) ≤
      Bamler.Compactness.massDistribution (μ.probability s) r ε := by
  apply μ.massDistribution_ge_gaussian F hF s t hτ hε hε1 hr htime _ hV
  have hc : ((τ * (H : ℝ)) ^ (1 / (3 : ℝ))) ^ 3 = τ * H := by
    simpa using Real.rpow_inv_natCast_pow (mul_nonneg hτ.le H.coe_nonneg) (by norm_num : 3 ≠ 0)
  have h := pow_le_pow_left₀ (by positivity) hscale 3
  rw [mul_pow, hc] at h
  nlinarith
end Bamler.MetricFlow
