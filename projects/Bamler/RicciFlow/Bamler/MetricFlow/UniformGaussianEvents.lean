/-
Copyright (c) 2026 Bennett Chow. All rights reserved.
No license is granted by this file.
Authors: Bennett Chow (Codex-assisted)
-/
import RicciFlow.Bamler.MetricFlow.EventMassTransfer
/-! # Uniform Gaussian event bounds for varying flows -/
universe u v w
open MeasureTheory MeasureTheory.ProbabilityMeasure ProbabilityTheory
  Set Filter TopologicalSpace Bamler
open scoped ENNReal NNReal Topology
namespace Bamler.MetricFlow
variable {I : Set ℝ}
/-- Explicit Gaussian event control using a terminal ball and a positive lower time gap. -/
theorem comp_mass_ge_of_kernel_profile (F : MetricFlow.{u} I)
    (s t : I) (hst : s < t) (ν : ProbabilityMeasure (F.Slice t))
    (x : F.Slice t) {a R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ)
    (hgap : τ ≤ (t : ℝ) - s) {A : Set (F.Slice s)} (hA : MeasurableSet A)
    (hx : gaussianProfile a ≤ (F.kernel s t hst.le x).real A) :
    ENNReal.ofReal (gaussianProfile (a - R / Real.sqrt τ)) *
      (ν : Measure (F.Slice t)) (Metric.ball x R) ≤
      (F.kernel s t hst.le ∘ₘ (ν : Measure (F.Slice t))) A := by
  rw [Measure.bind_apply hA (F.kernel s t hst.le).aemeasurable]
  calc
    _ = ∫⁻ y in Metric.ball x R,
        ENNReal.ofReal (gaussianProfile (a - R / Real.sqrt τ))
        ∂(ν : Measure (F.Slice t)) := (setLIntegral_const _ _).symm
    _ ≤ ∫⁻ y in Metric.ball x R, F.kernel s t hst.le y A
        ∂(ν : Measure (F.Slice t)) := by
      apply setLIntegral_mono' Metric.isOpen_ball.measurableSet
      intro y hy
      have hdist : dist x y ≤ R := by
        rw [dist_comm]
        exact (Metric.mem_ball.mp hy).le
      have hdiv := div_le_div₀ hR hdist
        (Real.sqrt_pos.mpr hτ) (Real.sqrt_le_sqrt hgap)
      have hb := (strictMono_gaussianProfile.monotone (sub_le_sub_left hdiv a)).trans
        (F.gaussianProfile_sub_dist_le_kernel_real s t hst hA x y hx)
      exact (ENNReal.ofReal_le_ofReal hb).trans_eq (ofReal_measureReal (measure_ne_top _ _))
    _ ≤ _ := setLIntegral_le_lintegral _ _

/-- Uniform small-event control for varying metric flows, from a common positive
terminal ball mass and time gap. The event and earlier slice may vary arbitrarily. -/
theorem eventually_uniform_kernel_event_control
    {ι : Type w} (l : Filter ι) (I : ι → Set ℝ) (F : ∀ i, MetricFlow.{u} (I i))
    (s t : ∀ i, I i) (hst : ∀ i, s i < t i)
    (ν : ∀ i, ProbabilityMeasure ((F i).Slice (t i)))
    (x : ∀ i, (F i).Slice (t i)) {R τ : ℝ} (hR : 0 ≤ R) (hτ : 0 < τ)
    (hgap : ∀ᶠ i in l, τ ≤ (t i : ℝ) - s i) {m : ℝ≥0∞} (hm : 0 < m)
    (hball : ∀ᶠ i in l, m ≤ (ν i : Measure ((F i).Slice (t i))) (Metric.ball (x i) R)) :
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ≥0∞, 0 < δ ∧ ∀ᶠ i in l,
      ∀ A : Set ((F i).Slice (s i)), MeasurableSet A →
        ((F i).kernel (s i) (t i) (hst i).le ∘ₘ
          (ν i : Measure ((F i).Slice (t i)))) A < δ →
        (F i).kernel (s i) (t i) (hst i).le (x i) A ≤ ENNReal.ofReal ε := by
  intro ε hε
  obtain ⟨a, ha⟩ := (tendsto_gaussianProfile_atBot.eventually (gt_mem_nhds hε)).exists
  let δ := ENNReal.ofReal (gaussianProfile (a - R / Real.sqrt τ)) * m
  refine ⟨δ, ENNReal.mul_pos (ENNReal.ofReal_pos.mpr (gaussianProfile_mem_Ioo _).1).ne'
    hm.ne', ?_⟩
  filter_upwards [hgap, hball] with i hi hbi
  intro A hA hsmall
  have hlt : ((F i).kernel (s i) (t i) (hst i).le (x i)).real A < gaussianProfile a := by
    apply lt_of_not_ge
    intro hlarge
    exact not_le_of_gt hsmall ((mul_le_mul' le_rfl hbi).trans
      ((F i).comp_mass_ge_of_kernel_profile (s i) (t i) (hst i) (ν i)
        (x i) hR hτ hi hA hlarge))
  have hreal := ENNReal.ofReal_le_ofReal (hlt.trans ha).le
  rwa [ofReal_measureReal (measure_ne_top _ _)] at hreal
end Bamler.MetricFlow
